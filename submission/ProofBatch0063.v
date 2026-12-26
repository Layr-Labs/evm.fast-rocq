From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0042 ProofBatch0026 ProofBatch0025 ProofBatch0046 ProofBatch0009 ProofBatch0030 ProofBatch0018 ProofBatch0043 ProofBatch0045 ProofBatch0004 ProofBatch0013 ProofBatch0015 ProofBatch0022 ProofBatch0005 ProofBatch0001 ProofBatch0034 ProofBatch0054 ProofBatch0036 ProofBatch0023 ProofBatch0053 ProofBatch0027 ProofBatch0024 ProofBatch0016 ProofBatch0029 ProofBatch0049 ProofBatch0008 ProofBatch0012 ProofBatch0047 ProofBatch0056 ProofBatch0006 ProofBatch0037 ProofBatch0038 ProofBatch0055 ProofBatch0044 ProofBatch0011 ProofBatch0041 ProofBatch0033 ProofBatch0035 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0021 ProofBatch0051 ProofBatch0061 ProofBatch0003 ProofBatch0007 ProofBatch0028 ProofBatch0048 ProofBatch0058 ProofBatch0057 ProofBatch0062 ProofBatch0019 ProofBatch0020 ProofBatch0060 ProofBatch0059 ProofBatch0010 ProofBatch0031 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1200.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import SourceSemantics.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Local Opaque guestAst.
Import Qz2ef Qz9f4 Qzd24.
Import Qzda3 Qzdde Qzddf Qzde0 Qzde1 Qz36b Qz4f8 Qz791 Qz255 Qz30f Qzd9f Qzde2 Qz312 Qza1 Qzde3 Qzda2 Qzda1 Qz206 Qz375 Qz9f5 Qz3ba Qza0 Qz377 Qz79d Qz79a.
Import Qzb12 Qz9e7.
Import Qzb17 Qz848 Qz847 Qz1bd Qz1a0 Qzaf Qz9ad Qzde4 Qz96.
Import alignment.
Import Qzde5.
Import Qzde6 Qzde7 Qz79a Qzd9d Qz10f Qz112.
Import lemmas.
Import asm.
Import panLang.
Import Qzde8 Qz33b Qz1d6 Qz1e2 Qz459 Qz248 Qz30f Qz190.
Import Qz99 Qzb0 Qzde9 Qz9aa Qz9cb.
Local Opaque guestAst guest_table evaluate.
Import Qza27.
Import Qz1d1 Qz105 Qza0.
Import Qze96 Qz7a1 Qz918 Qz822 Qz22 Qz9b Qz1a0 Qz13b Qzd5 Qz1b8.
Import Qze97 Qz1bd Qz19f Qz1e6 Qz505 Qzc4 Qza1.

Import Qz525 Qz848 Qz81f Qz5c2 Qz5c0 Qz2c1 Qz12b.
Import Qzeae Qzed7 Qze11.
Import Qzd8c Qze02 Qzd80 Qz5bd Qza0c Qz89e Qz80b Qz819.
Import Qzdfd Qze99 Qz136.
Import Qzeab Qze97 Qze98.
Import Qz166 Qz36b Qz190 Qz352 Qz2dc Qz769.
Lemma returned_root_fee_debit {F}(s t:state 64 F) child fee:
mapped s ->frame_record child ->active_child s child ->fee<dimword 64 ->evaluate(fee_for fee,s)=(None,t) ->
cell_nat t child 64+fee=cell_nat s child 64.
Proof.
intros M Fr Ev Fit Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & v & u & (vs & Args & Lookup & _) & Call & Frame & _).
change(Some [ValWord(n2w fee)]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M),literal_charge_lookup in Lookup;injection Lookup as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(A:has_word entry(strlit "amount")(n2w fee))by(unfold entry,has_word;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(gas_cell s child 64)as[before]eqn:Gas.
pose proof(charge_gas_debit entry u child before (n2w fee) v Ev A
(frame_slot_read entry child 64 before Ev (scalar_frame_access s child 64 M Fr ltac:(lia) eq_refl) Gas) Call)as(after & Paid & Eq).
assert(Mem:memory t=memory u)by exact(f_equal (@memory _ _) Frame).
unfold cell_nat;rewrite Gas;unfold gas_cell;rewrite Mem,Paid;rewrite w2n_n2w,N.mod_small in Eq by exact Fit;exact Eq.
Qed.
Theorem finished_warming_debit {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\exists fee,(fee=100 \/fee=3000) /\cell_nat warmed child 64+fee=cell_nat copied child 64 /\gas_cell warmed child 192=gas_cell copied child 192.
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
assert(C64:cell_nat mid child 64=cell_nat copied child 64)by(unfold cell_nat,gas_cell;rewrite Mem;reflexivity).
assert(Sep:forall j,List.In j [64;192] ->framed_table_word owns(child+n2w j)%w).
{ intros j J;right;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top;change(2952790016<=w2n child)in Low;change(2952790016<=w2n(child+n2w j)%w);destruct J as[<-|[<-|[]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Apart:forall i,List.In i [64;184] ->(child+n2w 192)%w<>(child+n2w i)%w).
{ intros i [<-|[<-|[]]] E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
destruct(negb _)in Branch.
- destruct(paid_message_tables mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw & Nm & _).
split;[unfold has_word;rewrite Nm;exact Km|split;[exact Gw|]].
exists 100;split;[now left|split].
+ rewrite <-C64;exact(returned_root_fee_debit mid warmed child 100 Mm Fr Em ltac:(change(100<18446744073709551616);lia) Branch).
+ destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_ & _ & Paid).
unfold gas_cell;rewrite(Paid _ (Apart 64 ltac:(cbn;auto)) (Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
- destruct(seq_done _ _ _ _ Branch)as(paid & Fee & Warm).
destruct(paid_message_tables mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp & Np & GpGl & Sp & Vp).
assert(Kp:has_word paid(strlit "daddr")key)by(unfold has_word;rewrite Np;exact Km).
destruct(warm_message_words paid warmed child tab key bs tx msg fence first owns (mapped_preserved _ _ _ _ Fee Mm) Kp ltac:(now rewrite GpGl) Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw & Gw & Keep).
split;[unfold has_word;rewrite Nw;exact Kp|split;[exact Gw|]].
exists 3000;split;[now right|split].
+ rewrite <-C64;unfold cell_nat,gas_cell at 1;rewrite(Keep _ (Sep 64 ltac:(cbn;auto)));exact(returned_root_fee_debit mid paid child 3000 Mm Fr Em ltac:(change(3000<18446744073709551616);lia) Fee).
+ destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_ & _ & Paid).
unfold gas_cell;rewrite(Keep _ (Sep 192 ltac:(cbn;auto))),(Paid _ (Apart 64 ltac:(cbn;auto))(Apart 184 ltac:(cbn;auto))),Mem;reflexivity.
Qed.
End Qz1200.

Module Qz1201.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzdfd Qze13 Qzea8 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.
Import Qz822.
Import Qzd8c Qzd7d Qzea9 Qze98 Qzeaa Qz918 Qze02 Qze9d.
Import Qz79a Qzde7 Qz96 Qz36b Qze9e Qzeaf Qzeb1 Qzeb3 Qzeb5 Qzeae Qzeb6 Qz4f8 Qz136 Qze8f Qze96 Qzdea.
Import Qzed4 Qzed3.
Import Qz876 Qze11 Qzd9f Qzed6 Qzed8 Qzed9 Qzea7 Qzebd Qzd5.
Import Qz115a.
Import Qz1200 Qz2dc Qz352.
Theorem delegation_guard_debit input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(forall j,List.In j [64;192] ->dispatch_order en(child+n2w j)%w) ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
exists fee,(fee=0 \/fee=100 \/fee=3000) /\cell_nat ended child 64+fee=cell_nat gate child 64 /\gas_cell ended child 192=gas_cell gate child 192.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Orders Handle Run.
assert(Safe:forall i,List.In i [64;192] ->untouched_dispatch_slot i)by(intros i [<-|[<-|[]]];unfold untouched_dispatch_slot;cbn;intuition lia).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall i,List.In i [64;192] ->gas_cell ended child i=gas_cell u child i).
{ intros u Edge E i J;exact(final_dispatch_slot en u ended child msg rv i Me Ev Cells Fr Link Size (Safe i J)(Orders i J)Edge E). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exists 0;split;[now left|split];[unfold cell_nat;rewrite(Fin gate (reached_trans _ _ _ _ _ _ At Visit)End 64 ltac:(cbn;auto));lia|exact(Fin gate (reached_trans _ _ _ _ _ _ At Visit)End 192 ltac:(cbn;auto))].
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
pose proof(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as Final.
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_debit copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & fee & Fee & Debit & Spill).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Below:forall j,List.In j [64;192] ->scratchStart<=w2n(child+n2w j)%w).
{ intros j [<-|[<-|[]]];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Suffix:forall j,List.In j [64;192] ->gas_cell ended child j=gas_cell warmed child j).
{ intros j J;rewrite(Final j J);change(gas_cell(state_frame end_arm)child j=gas_cell warmed child j);rewrite Frame,Eq,Back;change(gas_cell z child j=gas_cell warmed child j).
rewrite(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size (Safe j J)AtStores Done).
unfold gas_cell;apply Wcode;right;exact(conj(Below j J)(Orders j J)). }
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall j,List.In j [64;192] ->gas_cell copied child j=gas_cell gate child j).
{ intros j J;unfold gas_cell;apply Wcopy;right;change(w2n heap_limit)with scratchStart in Hi.
pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey).
change(w2n heap_limit)with scratchStart in Limit;pose proof(Below j J);lia. }
exists fee;split;[now right|split].
+ unfold cell_nat in *;rewrite(Suffix 64 ltac:(cbn;auto)),<-(Copy 64 ltac:(cbn;auto));exact Debit.
+ rewrite(Suffix 192 ltac:(cbn;auto)),Spill;exact(Copy 192 ltac:(cbn;auto)).
Qed.
End Qz1201.

Module Qz1202.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import SourceSemantics.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Local Opaque guestAst.
Import Qz2ef Qz9f4 Qzd24.
Import Qzda3 Qzdde Qzddf Qzde0 Qzde1 Qz36b Qz4f8 Qz791 Qz255 Qz30f Qzd9f Qzde2 Qz312 Qza1 Qzde3 Qzda2 Qzda1 Qz206 Qz375 Qz9f5 Qz3ba Qza0 Qz377 Qz79d Qz79a.
Import Qzb12 Qz9e7.
Import Qzb17 Qz848 Qz847 Qz1bd Qz1a0 Qzaf Qz9ad Qzde4 Qz96.
Import alignment.
Import Qzde5.
Import Qzde6 Qzde7 Qz79a Qzd9d Qz10f Qz112.
Import lemmas.
Import asm.
Import panLang.
Import Qzde8 Qz33b Qz1d6 Qz1e2 Qz459 Qz248 Qz30f Qz190.
Import Qz99 Qzb0 Qzde9 Qz9aa Qz9cb.
Local Opaque guestAst guest_table evaluate.
Import Qza27.
Import Qz1d1 Qz105 Qza0.
Import Qze96 Qz7a1 Qz918 Qz822 Qz22 Qz9b Qz1a0 Qz13b Qzd5 Qz1b8.
Import Qze97 Qz1bd Qz19f Qz1e6 Qz505 Qzc4 Qza1.

Import Qze98 Qz4ab Qz974 Qz4a1 Qze93 Qz49e Qze8e.
Import Qz49b Qz12b Qze9b Qzc4 Qz96 Qz190 Qz36b Qz352 Qz48a.
Lemma rejected_root_fee {F}(s t:state 64 F) child n err:
mapped s ->frame_record child ->active_child s child ->n<dimword 64 ->
evaluate(fee_for n,s)=(Some(Exception(strlit "EvmErr")err),t) ->cell_nat s child 64<n.
Proof.
intros M Fr Ev Fit E;assert(Fn:FLOOKUP(code s)(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(rewrite(proj1 M);exact(gas_fee_lookup false)).
destruct(unary_exception s t (strlit "charge_gas")(strlit "amount")(Const(n2w n))(n2w n)(function_body guestFn_charge_gas) _ err Fn eq_refl E)as(z & Call & _).
set(en:=unary_entry s (strlit "amount")(n2w n))in *.
destruct(gas_cell s child 64)as[bal]eqn:Bal.
pose proof(frame_slot_read en child 64 bal Ev (scalar_frame_access s child 64 M Fr ltac:(lia) eq_refl) Bal)as Read.
rewrite evaluate_eqn in Call;cbn [function_body guestFn_charge_gas body evaluate_body] in Call.
unfold frame_slot,gas_load,gas_addr in Read;rewrite Read in Call;destruct(bool_decide _)in Call;[|discriminate].
lazymatch type of Call with context[evaluate(Seq ?p ?q,?st)]=>set(stage:=st) in *;destruct(evaluate(Seq p q,stage))as[r last]eqn:Run in Call;injection Call as -> _;
pose proof(raise_before_suffix p q stage last err (proj1 M)(clean_dispatch_statement q eq_refl) Run)as Guard end.
assert(B:has_word stage(strlit "gl")bal /\has_word stage(strlit "amount")(n2w n))by(unfold stage,en,unary_entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct B as(G & Cost);rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite G,Cost in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
unfold cell_nat;rewrite Bal;rewrite w2n_n2w,N.mod_small in Guard by exact Fit.
destruct(N.ltb_spec(w2n bal)n);[assumption|];cbn in Guard;rewrite(evaluate_eqn panLang.Skip)in Guard;discriminate.
Qed.
Lemma raised_warming_shortfall {F}(copied last:state 64 F)err child:
mapped copied ->frame_record child ->active_child copied child ->evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")err),last) ->
cell_nat copied child 64<3000.
Proof.
intros M Fr Ev Run;pose proof(proj1 M)as C;rewrite(proj1 cold_access_shape)in Run.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "is_warm_address") eq_refl) (reached_root _ copied) Run)as(vs & b & ls & rt & v & z & fin & Args & Look & _ & Test & _ & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(warm_lookup_data_frame c z _ C Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Cm:code mid=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Test);exact C).
rewrite(proj2 cold_access_shape)in Tail.
pose proof(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement after_warming eq_refl) Tail)as Branch.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[w]| |]|]eqn:G;try discriminate Branch.
assert(Em:active_child mid child)by(unfold active_child;rewrite(f_equal snd Data:globals mid=globals copied);exact Ev).
assert(Vm:mapped mid)by(split;[exact Cm|change(memaddrs z=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Test));exact(proj2 M)]).
assert(Eq:cell_nat mid child 64=cell_nat copied child 64)by(unfold cell_nat,gas_cell;rewrite(f_equal fst Data:memory mid=memory copied);reflexivity).
destruct(negb _)in Branch.
- pose proof(rejected_root_fee mid fin child 100 err Vm Fr Em ltac:(change(100<18446744073709551616);lia) Branch);lia.
- pose proof(rejected_root_fee mid fin child 3000 err Vm Fr Em ltac:(change(3000<18446744073709551616);lia)(raise_before_suffix _ _ mid fin err Cm (clean_dispatch_statement delegated_warm eq_refl) Branch));lia.
Qed.
End Qz1202.

Module Qz1203.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzdfd Qze13 Qzea8 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.
Import Qz822.
Import Qzd8c Qzd7d Qzea9 Qze98 Qzeaa Qz918 Qze02 Qze9d.
Import Qz79a Qzde7 Qz96 Qz36b Qze9e Qzeaf Qzeb1 Qzeb3 Qzeb5 Qzeae Qzeb6 Qz4f8 Qz136 Qze8f Qze96 Qzdea.
Import Qzed4 Qzed3.
Import Qz876 Qze11 Qzd9f Qzed6 Qzed8 Qzed9 Qzea7 Qzebd Qzd5.
Import Qz115a.
Import Qz1200 Qz2dc Qz352.
Import Qz1202.
Theorem rejected_guard_shortfall {F}(gate ended:state 64 F) child rv bs tx msg fence first owns:
mapped gate ->frame_record child ->message_tables_owning gate bs tx msg fence first owns ->message_warm_handle gate child msg ->
evaluate(delegation_guard_tail,gate)=(preparation_outcome true rv,ended) ->cell_nat gate child 64<3000.
Proof.
intros M Fr G Handle Run.
destruct(finished_delegated_buffer gate ended true rv bs tx msg fence first owns M G Run)
as[(Bad & _)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)];[discriminate|].
destruct(copied_warm_handle gate copied child bs tx msg fence first owns key stop Fr G Handle Obs)as(tab & Ec & _).
pose proof(raised_warming_shortfall copied last rv child (path_mapped _ _ _ _ M Where) Fr Ec Rest)as Bound.
pose proof G as(hp & old & fresh & warm & Hptr & _).
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
unfold cell_nat,gas_cell in *;rewrite Wcopy in Bound;[exact Bound|right].
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey).
change(w2n heap_limit)with scratchStart in Limit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1203.

Module Qz1204.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzea6 Qzea7 Qzdfd Qze13 Qzea8 Qzd0e Qzcf7 Qzd02 Qze7b Qze0e.
Import Qz822.
Import Qzd8c Qzd7d Qzea9 Qze98 Qzeaa Qz918 Qze02 Qze9d.
Import Qz79a Qzde7 Qz96 Qz36b Qze9e Qzeaf Qzeb1 Qzeb3 Qzeb5 Qzeae Qzeb6 Qz4f8 Qz136 Qze8f Qze96.
Import Qzeb7 Qzecd Qzebd Qzea4 Qzde9 Qze8c Qzdea Qz37d Qz79c Qze95 Qze93 Qz876.
Import Qzed5 Qzeda.
Import Qz115b.
Import Qz1201 Qz2dc Qz352.
Import Qze94 Qz1203.
Theorem system_dispatch_gas_result input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
(forall j,List.In j [64;192] ->dispatch_order en(child+n2w j)%w) ->evaluate(dispatch_body,en)=(preparation_outcome raised rv,ended) ->
if raised then cell_nat en child 64<3000 else exists fee,(fee=0 \/fee=100 \/fee=3000) /\cell_nat ended child 64+fee=cell_nat en child 64 /\gas_cell ended child 192=gas_cell en child 192.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord Orders Run.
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
{ destruct raised;[exact(exceptional_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)|];exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct raised.
- pose proof(rejected_guard_shortfall gate z child rv bs tx msg fence first base (path_mapped _ _ _ _ Me Site) Fr Gg Handle R)as Short.
unfold cell_nat,gas_cell in Short;rewrite Obs in Short;[exact Short|right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|apply Orders;cbn;auto]].
- destruct(delegation_guard_debit input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Orders Handle R)as(fee & Fee & Debit & Spill).
assert(Origin:forall j,List.In j [64;192] ->gas_cell gate child j=gas_cell en child j).
{ intros j J;unfold gas_cell;apply Obs;right;split;[destruct J as[<-|[<-|[]]];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact(Orders j J)]. }
assert(E:memory ended=memory z).
{ change(memory(state_frame ended)=memory z);now rewrite Final,Exit,Z. }
exists fee;split;[exact Fee|split].
+ unfold cell_nat in *;unfold gas_cell at 1;rewrite E;rewrite <-(Origin 64 ltac:(cbn;auto));exact Debit.
+ unfold gas_cell at 1;rewrite E;change(gas_cell z child 192=gas_cell en child 192);rewrite Spill;exact(Origin 192 ltac:(cbn;auto)).
Qed.
End Qz1204.

Module Qz1205.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition retdata_copy:=discard "memcpy"[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")].
Definition retdata_length_store:prog 64:=Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 152)])(Var Local(strlit "n")).
Definition retdata_publish:=Seq retdata_length_store (panLang.Return(panLang.Const(n2w 0))).
Definition retdata_tail:=Seq retdata_copy retdata_publish.
Definition retdata_nonzero:=match function_body guestFn_set_retdata with Seq _ p=>p|_=>panLang.Skip end.
Definition retdata_capacity_test:=match retdata_nonzero with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Example retdata_tail_site:retdata_nonzero=Dec(strlit "cap")One(gas_load(strlit "ev")216)
(Dec(strlit "dst")One(gas_load(strlit "ev")144)(Seq retdata_capacity_test retdata_tail)).
Proof. reflexivity. Qed.
Example retdata_publish_quote:guest_quote statement_steps 0 retdata_publish=Some 8.
Proof. vm_compute;reflexivity. Qed.
Theorem retdata_tail_frame {F}(s t:state 64 F) ev dst len rv k:
code s=guest_table ->active_child s ev ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(retdata_tail,s)=(Some(panSem.Return rv),t) ->source_work statement_steps retdata_tail s=Some k ->
k<=51+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ gas_cell t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev D N Fit Room E W.
destruct(returned_seq_grade _ _ _ _ _ _ (fun st en v Run=>frame_statement_exit retdata_copy eq_refl st en v Run) E W)
as(u & i & j & Copy & I & Rest & J & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy) C)as Cu.
pose proof(Qz422.copy_call_range s u (Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n")) dst (w2n len) C D ltac:(rewrite n2w_w2n;exact N) Fit Room Copy)as Bytes.
pose proof(Qz19d.copy_call_fine s (Var Local(strlit "dst"))(Var Local(strlit "p"))(Var Local(strlit "n"))(w2n len) C ltac:(rewrite n2w_w2n;exact N) Fit None u i Copy ltac:(discriminate) I)as Price.
pose proof(guest_quote_sound statement_steps 0 retdata_publish 8 retdata_publish_quote u j Cu J)as Tail.
assert(Keys:forall key,FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intro key;exact(full_globals_sound key _ (preserves_key_sound key 3) retdata_copy ltac:(vm_compute;reflexivity) s u None C Copy). }
destruct(discard_done _ _ _ _ Copy)as(Loc & _).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Put & End).
apply return_zero_state in End;subst t.
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Eu:active_child u ev)by(unfold active_child;rewrite Keys;exact Ev).
assert(Nu:has_word u(strlit "n")len)by(unfold has_word;rewrite Loc;exact N).
destruct(stored_word u v _ (Var Local(strlit "n")) _ len (gas_address_eval u _ ev 152 Eu) Nu Put)as(_ & Len & Other).
split;[change(i<=4+(38+96*(w2n len/8+w2n len mod 8)))in Price;lia|].
cbn[empty_locals set_locals globals memory];split;[intro key;rewrite G;apply Keys|split;[exact Len|intros a Out Miss;rewrite Other by exact Miss;apply Bytes;exact Out]].
Qed.
End Qz1205.

Module Qz1206.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz11 Qz13b Qz422 Qzd5.


Lemma return_copy_preserves_meter {F}(s t:state 64 F) ev rec tail dst src len base n:
code s=guest_table ->separated_records ev rec tail ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->
w2n base+n<=w2n rec ->evaluate(discard "memcpy"[dst;src;len],s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo D N Before Run a A;pose proof(proj1(placed_basic _ _ _ Geo)) as Room.
pose proof(proj1(proj2 Geo)) as Gap.
apply(copy_call_range s t dst src len base n C D N ltac:(lia) ltac:(lia) Run);right.
lia.
Qed.
End Qz1206.

Module Qz1207.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz13b.
Import Qz1206 Qz1d2 Qz2c0 Qz129 Qz2d9 Qz11 Qz8a.
Import Qz422 Qzd5.
Definition selected_output_range {F}(s:state 64 F)(floor roof:N):=exists size,
has_word s(strlit "out_size")size /\forall len,eval s(child_gas_load 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len) in copied=0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
floor<=w2n(base+off)%w /\w2n(base+off)%w+copied<=roof.
Theorem selected_copy_frame {F}(s t:state 64 F) floor roof:
code s=guest_table ->roof+32<dimword 64 ->selected_output_range s floor roof ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n a+8<=floor \/roof<=w2n a ->memory t a=memory s a.
Proof.
intros C Fit (size & Size & Window) Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");child_gas_load 128]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Mem:memory st=memory s) by exact(f_equal (@memory 64 F) Same).
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:has_word st(strlit "actual")actual) by(unfold has_word,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual=N.min(w2n size)(w2n len)) by(unfold actual;rewrite selected_nat;reflexivity).
specialize(Window len eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;rewrite A in Body;cbn [ValWord word_cmp] in Body.
destruct(decide(actual=n2w 0)) as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & Lo & W)].
+ change(N.min(w2n size)(w2n len)=0)in Z;rewrite Z in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:has_word st(strlit "out_start")off) by(unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base)) by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=guest_table) by(change(code(state_frame st)=guest_table);rewrite Fr;exact C).
pose proof(sum_of_loads st (gas_load(strlit "ev")24)(Var Local(strlit "out_start")) base off Bs Here) as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(Qz422.copy_call_range st u _ (gas_load(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w (w2n actual) Cs Dst);[rewrite n2w_w2n;exact A|lia|lia|exact Body|lia].
Qed.
End Qz1207.

Module Qz1208.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Definition retdata_zero_test:exp 64:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)).
Definition retdata_grow_test:exp 64:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "n")).
Lemma skipped_test_work {F}(s:state 64 F) g yes q k:
eval s g=Some(ValWord(n2w 0)) ->source_work statement_steps q s=Some k ->
source_work statement_steps(Seq(If g yes panLang.Skip)q)s=Some(3+operand_steps g+k).
Proof.
intros G W;assert(Skip:evaluate(If g yes panLang.Skip,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. }
rewrite source_work_unfold;cbn[work_layer];rewrite Skip,G.
change(prefix_grade 1(sum_grades(Some((1+operand_steps g)+1))(work_layer statement_steps(source_work statement_steps)q s))=Some(3+operand_steps g+k)).
rewrite <-source_work_unfold,W.
change(Some(1+((1+operand_steps g+1)+k))=Some(3+operand_steps g+k));f_equal;lia.
Qed.
Theorem reused_retdata_body {F}(s t:state 64 F) ev dst cap len rv k:
code s=guest_table ->active_child s ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps(function_body guestFn_set_retdata)s=Some k ->
k<=73+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ gas_cell t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0))).
{ cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
lazymatch type of E with _=>change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E end.
apply(skipped_guard _ _ _ _ _ _ Z)in E.
rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & EC & R & ->).
rewrite Cap in EC;injection EC as <-.
set(sc:=set_var(strlit "cap")(ValWord cap)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & ED & Run & ->).
change(eval s(gas_load(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as <-.
set(sd:=set_var(strlit "dst")(ValWord dst)sc)in *.
assert(D:has_word sd(strlit "dst")dst /\has_word sd(strlit "n")len /\has_word sd(strlit "cap")cap)
by(unfold sd,sc,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct D as(D & N' & B).
assert(G:eval sd retdata_grow_test=Some(ValWord(n2w 0))).
{ cbn[retdata_grow_test eval];rewrite B,N';cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_ge _ _) Reuse);reflexivity. }
apply(skipped_guard _ _ retdata_grow_test _ _ _ G)in Run.
destruct(source_work_total statement_steps retdata_tail sd)as(j & J).
destruct(retdata_tail_frame sd b ev dst len rv j C Ev D N' Fit Room Run J)as(Price & Results).
split;[|exact Results].
unfold retdata_capacity_test,retdata_nonzero in Run || idtac.
let yes:=eval cbv [retdata_capacity_test retdata_nonzero function_body guestFn_set_retdata body] in retdata_capacity_test in lazymatch yes with If _ ?a _=>pose proof(skipped_test_work sd retdata_grow_test a retdata_tail j G J)as EJ end.
change(source_work statement_steps(Seq retdata_capacity_test retdata_tail)sd=Some(6+j))in EJ.
destruct(source_work_total statement_steps retdata_nonzero s)as(h & H).
assert(PriceH:h=10+(6+j)).
{ rewrite retdata_tail_site in H.
destruct(returned_decl_grade _ _ _ _ _ _ _ _ E H)as(c & x & v & EC & R1 & V & ->);rewrite Cap in EC;injection EC as <-.
destruct(returned_decl_grade _ _ _ _ _ _ _ _ R1 V)as(d & y & w & ED & R2 & W2 & ->).
change(eval s(gas_load(strlit "ev")144)=Some d)in ED;rewrite Dst in ED;injection ED as <-.
change(source_work statement_steps(Seq retdata_capacity_test retdata_tail)sd=Some w)in W2;rewrite EJ in W2;injection W2 as <-;change(5+(5+(6+j))=10+(6+j));lia. }
lazymatch type of W with _=>change(source_work statement_steps(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero)s=Some k)in W end.
lazymatch type of W with context[If _ ?yes _]=>pose proof(skipped_test_work s retdata_zero_test yes retdata_nonzero h Z H)as K end.
rewrite K in W;injection W as <-;change(6+h<=73+96*(w2n len/8+w2n len mod 8));lia.
Qed.

Import Qz4a2 Qz1c4 Qz1207.
Theorem reused_message_retdata {F}(s t:state 64 F) ev dst cap len k:
code s=guest_table ->active_child s ev ->eval s(child_gas_load 128)=Some(ValWord len) ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->w2n dst+w2n len<=dimword 64 ->
evaluate(message_set_retdata,s)=(None,t) ->source_work statement_steps message_set_retdata s=Some k ->
k<=82+96*(w2n len/8+w2n len mod 8) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ gas_cell t ev 152=Word len /\
(forall a,(w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->a<>(ev+n2w 152)%w ->memory t a=memory s a).
Proof.
intros C Ev N Cap Dst NZ Reuse Fit Room E W.
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & pc & ls & sh & rv & z & j & Args & Look & Body & J & -> & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]eqn:P in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(reused_retdata_body en z ev dst cap len rv j C Ev eq_refl Cap Dst NZ Reuse Fit Room Body J)as(Price & Frame)end.
split;[change(9+j<=82+96*(w2n len/8+w2n len mod 8));lia|exact Frame].
Qed.
End Qz1208.

Module Qz1209.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Definition retdata_allocate:prog 64:=panLang.Call(Some(Some(Local,strlit "dst"),None))(strlit "alloc")
[Qzb.increment(strlit "n")(n2w 8)].
Definition retdata_store i k:prog 64:=panLang.Store(gas_addr(strlit "ev")i)(Var Local k).
Definition grown_retdata_heap hp len:=heap_next hp (len+n2w 8)%w.
Theorem retdata_allocation {F}(s t:state 64 F) hp len:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")len ->w2n len+32<dimword 64 ->
evaluate(retdata_allocate,s)=(None,t) ->
let stop:=grown_retdata_heap hp len in
has_word t(strlit "dst")hp /\ has_word t(strlit "n")len /\ memory t=memory s /\
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n heap_limit.
Proof.
intros C HP Lim Len Fit E stop;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & sh & out & u & Args & L & Call & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(increment_eval s _ _ _ Len)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en u (len+n2w 8)%w out C eq_refl Call)as(base & P & Ext & Max & -> & Mem & G)end.
change(heap_ptr_at s base)in P;unfold heap_ptr_at in P,HP;rewrite HP in P;injection P as <-.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len|].
split;[exact Mem|split;[exact G|specialize(Ext Lim);rewrite frame_slot_offset in Ext by lia;unfold stop,grown_retdata_heap;lia]].
Qed.
Example retdata_grow_shape:retdata_capacity_test=If retdata_grow_test
(Seq retdata_allocate(Seq(retdata_store 144 (strlit "dst"))(retdata_store 216 (strlit "n")))) panLang.Skip.
Proof. reflexivity. Qed.
Theorem fresh_retdata_capacity {F}(s t:state 64 F) ev hp len cap:
code s=guest_table ->active_child s ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")len ->has_word s(strlit "cap")cap ->w2n cap<w2n len ->w2n len+32<dimword 64 ->
w2n ev+280<=dimword 64 ->evaluate(retdata_capacity_test,s)=(None,t) ->
let stop:=grown_retdata_heap hp len in
globals t=globals s|+(strlit "heap_ptr",ValWord stop) /\ w2n hp+w2n len+8<=w2n stop<=w2n heap_limit /\
has_word t(strlit "dst")hp /\has_word t(strlit "n")len /\ gas_cell t ev 144=Word hp /\gas_cell t ev 216=Word len /\
(forall a,a<>(ev+n2w 144)%w ->a<>(ev+n2w 216)%w ->memory t a=memory s a).
Proof.
intros C Ev HP Lim N Cap Small Fit Room E stop.
assert(G:eval s retdata_grow_test=Some(ValWord(n2w 1))).
{ cbn[retdata_grow_test eval];rewrite Cap,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,(proj2(N.ltb_lt _ _)Small);reflexivity. }
rewrite retdata_grow_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn iota in E.
destruct(seq_done _ _ _ _ E)as(u & Alloc & Stores).
destruct(seq_done _ _ _ _ Stores)as(v & Ptr & Count).
destruct(retdata_allocation s u hp len C HP Lim N Fit Alloc)as(D & Nu & Mu & Gu & Bounds).
assert(Eu:active_child u ev)by(unfold active_child;rewrite Gu,FLOOKUP_UPDATE;exact Ev).
destruct(stored_word u v _ (Var Local(strlit "dst")) _ hp (gas_address_eval u _ ev 144 Eu) D Ptr)as(_ & P & Other).
destruct(store_keeps_bindings _ _ _ _ Ptr)as(Lv & Gv).
assert(Ev':active_child v ev)by(unfold active_child;rewrite Gv;exact Eu).
assert(Nv:has_word v(strlit "n")len)by(unfold has_word;rewrite Lv;exact Nu).
destruct(stored_word v t _ (Var Local(strlit "n")) _ len (gas_address_eval v _ ev 216 Ev') Nv Count)as(_ & S & Other').
destruct(store_keeps_bindings _ _ _ _ Count)as(Lt & Gt).
split;[now rewrite Gt,Gv,Gu|split;[exact Bounds|]].
split;[unfold has_word;rewrite Lt,Lv;exact D|split;[unfold has_word;rewrite Lt;exact Nv|]].
split;[unfold gas_cell;rewrite Other';[exact P|intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|].
split;[exact S|intros a X Y;now rewrite Other',Other,Mu by assumption].
Qed.
End Qz1209.

Module Qz120a.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Import Qz171 Qz1209 Qz4a2 Qz1c4 Qzdfe.
Import alignment.
Definition fresh_retdata_frame {F}(s t:state 64 F) ev hp len:=
let stop:=grown_retdata_heap hp len in
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s|+(strlit "heap_ptr",ValWord stop))key) /\
w2n hp+w2n len+8<=w2n stop<=w2n heap_limit /\
gas_cell t ev 144=Word hp /\gas_cell t ev 152=Word len /\gas_cell t ev 216=Word len /\
(forall a,(w2n a+8<=w2n hp \/ w2n hp+w2n len<=w2n a) ->
(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
Theorem fresh_retdata_body {F}(s t:state 64 F) ev hp len cap rv:
code s=guest_table ->active_child s ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n ev ->w2n ev+280<=dimword 64 ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->w2n len+32<dimword 64 ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->fresh_retdata_frame s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
assert(NZ:len<>n2w 0)by(intro Eq;subst len;change(w2n cap<0)in Grow;lia).
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0)))by(cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E.
apply(skipped_guard _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & x & EC & R & ->);rewrite Cap in EC;injection EC as <-.
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after retdata_capacity_test retdata_tail entry b rv (fun a b v Run=>falls_through_sound retdata_capacity_test eq_refl a b _ Run) Body)as(u & Put & Tail).
assert(B:has_word entry(strlit "n")len /\has_word entry(strlit "cap")cap)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(fresh_retdata_capacity entry u ev hp len cap C Ev H Lim (proj1 B)(proj2 B) Grow Fit Room Put)
as(G & Bound & D & Nu & Ptr & Size & Before).
assert(Eu:active_child u ev)by(unfold active_child;rewrite G,FLOOKUP_UPDATE;exact Ev).
destruct(source_work_total statement_steps retdata_tail u)as(k & W).
destruct(retdata_tail_frame u b ev hp len rv k (eq_trans(evaluate_code_invariant _ _ _ _ Put) C) Eu D Nu Fit ltac:(pose proof(w2n_lt (grown_retdata_heap hp len));lia) Tail W)
as(_ & Keys & Len & After).
assert(Slots:forall i,List.In i [144;216] ->gas_cell b ev i=gas_cell u ev i).
{ intros i [<-|[<-|[]]];apply After;try(right;rewrite frame_slot_offset by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
unfold fresh_retdata_frame;split;[intro key;cbn[set_locals globals];rewrite Keys,G;reflexivity|split;[exact Bound|]].
split;[change(gas_cell b ev 144=Word hp);rewrite Slots by(cbn;auto);exact Ptr|split;[exact Len|]].
split;[change(gas_cell b ev 216=Word len);rewrite Slots by(cbn;auto);exact Size|].
intros a Out Away;change(memory b a=memory entry a);rewrite After by(auto;apply Away;cbn;auto);apply Before;apply Away;cbn;auto.
Qed.
Theorem fresh_message_retdata {F}(s t:state 64 F) ev hp len cap:
code s=guest_table ->active_child s ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n ev ->w2n ev+280<=dimword 64 ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->
evaluate(message_set_retdata,s)=(None,t) ->fresh_retdata_frame s t ev hp len.
Proof.
intros C Ev H Lim High Room N Cap Grow Fit E.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ E W)as(vs & pc & ls & sh & rv & z & j & Args & Look & Run & J & -> & _).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(fresh_retdata_body en z ev hp len cap rv C Ev H Lim High Room eq_refl Cap Grow Fit Run)end.
Qed.
End Qz120a.

Module Qz120b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qzd78.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66 Qzdff.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45 Qzd79.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.
Lemma bounded_message_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop (blk:bool) spec item:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i Hi;apply frame_slot_offset;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]].
+ unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in *;destruct blk;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(_ & _ & Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart;lia.
Qed.
Theorem bounded_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(bounded_message_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(bounded_message_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(bounded_message_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz120b.

Module Qz120c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qzd78.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45 Qzd79.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.
Import Qz11ea Qzeb2.
Import Qz120b Qzf33 Qzdff Qze74.
Lemma lookup_handles_heap_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((Rt & Cache & Idx) & Handles) Keys D B Keep.
pose proof Rt as(hp & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H P Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]]|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Qz120c.

Module Qz120d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qz2ef.
Import Qzb4 Qzf31 Qzd81 Qzf11 Qzf1f.
Import Qzf33.
Import Qz120c Qz11e9.
Lemma slot_helper_lookup_handles {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->frame_record ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & Look & _);rewrite(proj1 M)in Look.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en addr (proj1 M) Safe (p,en)(reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(allowed_callee k _ Closed s f args p ls rt (proj1 M) Enter Name)as Bdy.
exact(run_keeps_key _ _ Closed (p,en)(proj1 M) Bdy r t Run).
- intros addr H;apply Keep;intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia.
Qed.
Lemma pop_lookup_handles {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->active_child s ev ->frame_record ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
exact(proj2(proj2(stack_pop_frame s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(pop_exception_memory s t tag exn (proj1 M) Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read);now rewrite(proj1(stack_pop_frame s t ev sp rv Ev Read Run)).
+ now rewrite(f_equal snd(pop_exception_memory s t tag exn (proj1 M) Run):globals t=globals s).
- intros addr H;apply Keep;apply scratch_frame_slot_disjoint;try exact Fr;lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzeef Qzeee Qzee9 Qz4d4.
Import Qzf35 Qzf36 Qzf33 Qzef0 Qz136 Qzb4.
Lemma push_lookup_handles {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
{ intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_table_keys k In) s t _ (proj1 M) Run). }
all: destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[left;lia|apply scratch_frame_slot_disjoint;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr Small).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qz120d.

Module Qz120e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qz11f0 Qz11e9 Qz120d.
Definition indexed_stack_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
startup_stack s ev rec /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_transfer {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
state_frame t=state_frame s ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Frame (Stack & G).
assert(E:memory_globals t=memory_globals s)by(change(memory_globals(state_frame t)=memory_globals(state_frame s));now rewrite Frame).
split;[exact(startup_stack_data s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E (f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))].
Qed.
Lemma indexed_stack_same_data {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B (Stack & G);split;[exact(startup_stack_data s t ev rec E Stack)|exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first G E D B)].
Qed.
Lemma indexed_stack_phrase_flow {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>indexed_stack_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) Live Run Flow).
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_lookup_handles x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
Qed.
End Qz120e.

Module Qz120f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qzd78.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45 Qzd79.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.
Import Qz11ea Qzeb2.
Import Qz120b Qzf33 Qzdff Qze74.
Import Qzdfe Qz120e Qzd9f.
Lemma growing_lookup_handles {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros ((Rt & Cache & Idx) & Order) [H P Al Span BG TG D B Old].
pose proof Rt as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
split;[split;[eapply runtime_message_frame;eassumption|apply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop Rt H P (proj1 Span) Cache Idx D B);auto]|].
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Old;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End Qz120f.

Module Qz1210.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd80 Qz84d Qz84b Qzc45 Qz819 Qza12 Qzdff Qzd81 Qz848 Qz1a0 Qza0c Qzd75 Qzd7b Qz89e Qz9b.
Open Scope N_scope.

Definition lookup_layout_cell bs tx msg (items:list table_instance) (a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r items /\instance_segments r b len /\contained_word b len a.
Definition runtime_lookup_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma runtime_lookup_layout_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros (H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Stop Al Span BG TG Dom Byte Keep.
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


Lemma lookup_layout_below {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->w2n a+8<=w2n hp.
Proof.
intros(H & Al & Lim & Block & Tx & Msg & Top & End & _ & _ & _ & _ & _ & Group & _) a [B|[T|[M|(r & b & len & I & Seg & W)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Group r I))as(Base & Width & Stride & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Limit);lia.
Qed.
End Qz1210.

Module Qz1211.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qzd78.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66 Qzdff.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45 Qzd79.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.
Import Qz1210 Qz819.
Lemma cold_layout_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg (old++fresh) a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len;auto.
Qed.
Theorem cold_layout_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg (old++fresh) a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.

Lemma lookup_layout_without_warm bs tx msg old fresh warm a:
lookup_layout_cell bs tx msg (old++fresh) a ->lookup_layout_cell bs tx msg ((old++fresh)++warm) a.
Proof. intros[H|[H|[H|(r & b & len & In & Seg & Cell)]]];[left;exact H|right;left;exact H|right;right;left;exact H|right;right;right;exists r,b,len;split;[apply in_or_app;auto|auto]]. Qed.
Lemma layout_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros Layout Member base Off Slot R Grow Dom Byte Keep.
exact(cold_layout_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm blk spec item Layout Member Off Slot R Grow Dom Byte (fun a In=>Keep a (lookup_layout_without_warm bs tx msg old fresh warm a In))).
Qed.
Theorem layout_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros Layout H P Grow Cache Idx Dom Byte Keep.
exact(cold_layout_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout H P Grow Cache Idx Dom Byte (fun a In=>Keep a (lookup_layout_without_warm bs tx msg old fresh warm a In))).
Qed.
End Qz1211.

Module Qz1212.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cb Qz9cc Qz9cd Qz350 Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9d8 Qz819 Qz818.
Import Qz197 Qz1e2 Qzd12 Qzafd Qz505 Qza1 Qz1dd Qz2ef Qz1b8 Qzafb Qz34d Qz1d6 Qza27.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzd13 Qza07 Qzd5.
Import Qzd1f Qzd19.
Import Qze82 Qzb1b.
Import Qze83.
Import Qzdfc Qze0e Qze84 Qzd7f Qza01.
Import Qze85 Qzd78.
Import Qzfc5 Qz37c Qz5eb.
Import Qzf2c Qzf88 Qze02 Qz19f.
Import Qza12 Qzd7b Qze66.
Import Qza0c Qzf95 Qze32 Qzd80.
Import Qz1169 Qz116a.
Import Qz116b.
Import Qze6d Qzf0f Qzf8b Qzf96 Qzf8d Qze6a.
Import Qz116e Qz84d.
Import Qz116f.
Import Qzd97 Qzf12 Qzc45 Qzd79.
Import Qz1170 Qz1171.
Import Qzd81 Qz11e9 Qz11a8 Qz11b9 Qz769.
Import Qz11ea Qzeb2.
Import Qz120b Qzf33 Qzdff Qze74.
Import Qzdfe Qz120e Qzd9f.
Import Qz1210 Qz1211 Qz3c6 Qz819.
Definition indexed_lookup_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:=
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Lemma lookup_layout_exists {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
exists hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm.
Proof. intro H;pose proof H as(((hp & old & fresh & warm & Rest) & _) & _);exists hp,old,fresh,warm;split;assumption. Qed.
Theorem indexed_lookup_layout_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros(Layout & ((_ & Cache & Idx) & Order)) P Al Span BG TG D B Keep.
pose proof(runtime_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout P Al Span BG TG D B Keep)as New.
pose proof Layout as(H & _ & _ & _ & _ & _ & Top & End & _).
split;[exact New|split;[split;[exists stop,old,fresh,warm;exact New|exact(layout_message_indexes s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout H P (proj1 Span) Cache Idx D B Keep)]|]].
assert(Slots:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Fit;unfold load_table;rewrite Keep;[reflexivity|right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
Definition lookup_layout_assertion {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first hp:word 64)(old fresh warm:list table_instance):heap_assertion.
Proof.
refine {|cells:=lookup_layout_cell bs tx msg ((old++fresh)++warm);
holds:=fun m=>indexed_lookup_layout(set_memory m s)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm|}.
intros m m' Keep Layout;pose proof(proj1 Layout)as(H & Al & Lim & _).
exact(indexed_lookup_layout_frame (set_memory m s)(set_memory m' s) _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout H Al (conj(N.le_refl _)Lim) eq_refl eq_refl eq_refl eq_refl Keep).
Defined.
End Qz1212.

Module Qz1213.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qz120e Qz120c.
Lemma indexed_stack_store {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Low High A Width ((V & C & B & Stack) & G) E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia) ltac:(intros v Read;pose proof(Width v Read);lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
Qed.
End Qz1213.

Module Qz1214.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197 Qz190 Qz36b.
Import Qzf3b Qzf38.
Import Qz1213 Qz120e.
Lemma stack_swap_indexed_return {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(swap_pointer_bounds base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(swap_pointer_bounds base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(indexed_stack_store s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pa;lia) HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (indexed_stack_transfer s s6 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) WriteA)as Lu.
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(indexed_stack_store u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first Fr ltac:(unfold pb;lia) HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA) Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(indexed_stack_transfer z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qz1214.

Module Qz1215.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197.
Import Qz4a1 Qz49e Qzeec Qzf1a Qz11 Qz190 Qz36b.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower (Var Local(strlit "item")) (gas_load(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:function_body guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard (Raise(strlit "EvmErr")(panLang.Const(n2w 2))) panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import Qzf38 Qzf3c.
Import Qz120e Qz1214.
Lemma swap_call_indexed_bounds {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(indexed_stack_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(stack_swap_indexed_return en u ev rec (n2w 0) item sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_indexed {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(indexed_stack_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_indexed_bounds x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_indexed_bounds x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(indexed_stack_phrase_flow swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qz1215.

Module Qz1216.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.


Import Qzf38 Qzf33 Qzdff Qzf30 Qzd81 Qzf11 Qzf1f.
Import Qz11a8 Qz120e Qz11a9 Qz11e9 Qz11b9 Qz769.
Theorem immediate_suffix_indexed {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & Cache & Idx) & Handles).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
assert(W:forall addr,w2n addr+8<=w2n hp ->memory u addr=memory s addr)by(intros;rewrite Outside by(left;assumption);now rewrite Mem).
assert(Key:lookup_key s bs tx heap_limit)by(left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]).
split;[exact(proj1(lookup_heap_frame s u bs pl rows n bo arr tx log builder msg fence first hp heap_limit (proj1 Ix) Key Hp Gl ltac:(now rewrite(proj2 Mu),(proj2 M)) ltac:(congruence) W))|].
pose proof G as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Top & Fin & _);unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Slots:forall j,j+8<=176 ->load_table(memory u)msg j=load_table(memory s)msg j)by(intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]).
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles. }
pose proof(indexed_stack_phrase_flow immediate_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(indexed_stack_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qz1216.

Module Qz1217.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Import Qzf38 Qzf3e Qzf1a.
Import Qz1216 Qz120e.
Lemma immediate_body_indexed {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked nbytes) M Fr Live E Good).
- pose proof(indexed_stack_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked nbytes) M Fr Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
exact(immediate_suffix_indexed u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ E M) Fr A Size Lu Run Good).
Qed.
Theorem immediate_dispatch_indexed {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(immediate_body_indexed en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A Size (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body G)as Lu.
apply(indexed_stack_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End Qz1217.

Module Qz1218.
Import Qz324.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4.
Import Qzedc Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6 Qz1bd.
Import Qz36b Qz361 Qz136 Qzda1 Qz362 Qz4f8 Qz2d0 Qz202 Qzdfe Qz257 Qzd9f.
Import Qzf31 Qzd81 Qzf11 Qzf1f.
Import Qzf33 Qze74.
Import Qz11e9 Qz120c.
Lemma exception_lookup_handles {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t ev rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1218.

Module Qz1219.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.
Import Qz120e Qz1218.
Theorem indexed_handler_frame_call {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(indexed_stack_transfer z (set_locals (locals s) z) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(indexed_stack_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(indexed_stack_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(exception_lookup_handles entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem stack_frame_lookup_handles {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(indexed_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost [leaf|]]|]eqn:Path;try discriminate Check.
destruct(dispatch_route_sound _ _ _ Path (dispatch_entry s op) eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(indexed_stack_phrase_flow leaf (dispatch_entry s op) z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr (indexed_stack_transfer s (dispatch_entry s op) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl L) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz1219.

Module Qz121a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c Qzf1d.
Import Qzf38 Qzf3a Qzf3d Qzf3f Qzf40.
Import Qz1215 Qz1217 Qz1219 Qz120e.
Theorem swap_dispatch_indexed {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf1c.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_indexed en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body G)as Lu.
apply(indexed_stack_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem indexed_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold swap_byte_check,placed_byte_check in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A & B);apply N.leb_le in A,B.
apply(indexed_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(swap_dispatch_indexed b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first (conj A B) eq_refl M Fr (indexed_stack_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(stack_frame_lookup_handles s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
apply(indexed_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(immediate_dispatch_indexed b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first (conj A B) eq_refl M Fr (indexed_stack_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Run Good).
Qed.
End Qz121a.

Module Qz121b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c Qzf1d.
Import Qzf38 Qzf3a Qzf3d Qzf3f Qzf40.
Import Qzef1 Qzf4c.
Import Qz121a Qz1219 Qz120e.
Definition indexed_opcode_case {F}(s:state 64 F)(op:word 8):=
swap_byte_check(w2n op)=true \/(pop_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem indexed_case_frame {F}(s t:state 64 F)ev rec (op:word 8) bs pl rows n bo arr tx log builder msg fence first:
indexed_opcode_case s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros [Static|(Pop & Empty)] Fetch M Fr Low Gap Live Call;[exact(indexed_byte_frame s t ev rec (w2n op) bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)|].
apply(indexed_handler_frame_call s t ev rec (w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(w2w op))in *.
pose proof(proj2(empty_pop_dispatch en z (w2w op) r Pop eq_refl (proj1 M) Empty Run))as Eq.
exact(indexed_stack_transfer s z ev rec bs pl rows n bo arr tx log builder msg fence first Eq Live).
Qed.
End Qz121b.

Module Qz121c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qz47d Qzf54 Qz1e3 Qzf55.
Import Qz324.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz7b0.
Import Qze85.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qzb49 Qzb33.
Import Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd60.
Import Qzd72 Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4 Qzd9f.
Import Qz280 Qz47e Qz22 Qz274 Qz275 Qz12c Qz206 Qz203 Qz474 Qzf4f Qz47b Qz47c Qz2de Qzdfe.
Import Qz257 Qza1 ProtectedGlobal Qzf33 Qzf38 Qzd81.
Import Qz11f0 Qz11e9 Qz120c.
Lemma root_finish_indexed {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->evaluate(root_finish,s)=(None,t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Run;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k (fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k [<-|[<-|[<-|[]]]];apply Keys;reflexivity.
- intros;now rewrite(root_restore_memory _ _ Run).
Qed.
Theorem framed_root_indexed_stops {F}(mid fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
mapped mid ->lookup_handles mid bs pl rows n bo arr tx log builder msg fence first ->
has_word mid(strlit "done")(n2w 1) ->(forall ep,evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
lookup_handles fin bs pl rows n bo arr tx log builder msg fence first /\has_word fin(strlit "go")(n2w 0).
Proof.
intros M G Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
split;[|exact(root_finish_clears_go ep fin Branch)].
apply(root_finish_indexed ep fin bs pl rows n bo arr tx log builder msg fence first);[change(mapped(state_frame ep));rewrite Same;exact M| |exact Branch].
apply(lookup_handles_data mid ep bs pl rows n bo arr tx log builder msg fence first G);[change(memory_globals(state_frame ep)=memory_globals(state_frame mid));now rewrite Same|exact(f_equal (@memaddrs _ _)Same)|exact(f_equal (@be _ _)Same)].
Qed.
End Qz121c.

Module Qz121d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qz121b Qz120e Qz121c Qz11f0 Qz11e9 Qzf57.
Definition indexed_driver_live {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec.
Lemma indexed_handles_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame t=state_frame s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E I;exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first I (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)). Qed.
Theorem indexed_iteration_at {F} root(s:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached root s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached root s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached root s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->L x -> G y /\(enters_loop frame_guard y=true ->L y).
Proof.
intros L G M Finish Other.
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y)by(exact(fun x y=>indexed_handles_frame x y _ _ _ _ _ _ _ _ _ _ _ _)).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
intros x y j At Iter Work Time Before.
destruct(iteration_launch_results root s x y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- pose proof(Lf _ _ Frame Before)as Lm.
assert(Branch:G fin /\(has_word fin(strlit "go")(n2w 0) \/L fin)).
{ destruct(classic(unmodified_root mid))as[(Kind & Clean)|Rest];[|exact(Finish _ _ Site Done End Time Rest Lm)].
pose proof(path_mapped _ _ _ _ M Site)as Mm.
assert(Epi:forall ep,evaluate(Qz47d.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ destruct Clean as[Ok|(w & Snap & Count)];intro ep;[exact(clean_epilogue_state mid ep (proj1 Mm) Ok)|exact(matched_epilogue_state mid ep w (proj1 Mm) Snap Count)]. }
destruct(framed_root_indexed_stops mid fin bs pl rows n bo arr tx log builder msg fence first Mm (proj1 Lm) Done Epi Kind End)as(Gend & Stop);split;[exact Gend|now left]. }
destruct Branch as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(indexed_opcode_case a op))as[Test|Test];[|exact(Other a out op Site Fetch Test Body Time La)].
destruct La as(Ix & ev & rec & Fr & Low & Gap & Stack).
destruct(indexed_case_frame a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap (conj Stack Ix) Body)as(S & Io).
split;[exact Io|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.

Theorem indexed_driver_iteration {F}(s:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->L x -> G y /\(enters_loop frame_guard y=true ->L y).
Proof. exact(indexed_iteration_at driver s lower bs pl rows n bo arr tx log builder msg fence first). Qed.
End Qz121d.

Module Qz121e.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz314 Qz313 Qz256 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d Qz2d7.
Import Qza0.
Import Qz497 Qz121d Qzf0e Qzef0 Qz120c Qz11e9 Qzd9f Qz2d0 Qze74.
Definition suspended_operand_stack {F}(s:state 64 F) parent:=exists base sp cap,
gas_cell s parent 8=Word base /\ gas_cell s parent 16=Word sp /\ gas_cell s parent 232=Word cap /\
w2n sp<=w2n cap /\ 0<w2n cap<=1024 /\ scratchStart<=w2n base /\ w2n base+32*w2n cap<=w2n parent.
Lemma suspend_placed_stack {F}(s:state 64 F) parent:
placed_stack s parent ->suspended_operand_stack s parent.
Proof. intros(base & sp & cap & fp & top & A & B & C & D & E & H & J & _);exists base,sp,cap;tauto. Qed.
Lemma suspended_stack_frame {F}(s t:state 64 F) parent:
(forall i,List.In i [8;16;232] ->gas_cell t parent i=gas_cell s parent i) ->
suspended_operand_stack s parent ->suspended_operand_stack t parent.
Proof.
intros Keep (base & sp & cap & A & B & C & Rest);exists base,sp,cap;
rewrite !Keep by(cbn;auto);auto.
Qed.
Lemma parent_switch_index {F}(s:state 64 F) child rec parent previous bs pl rows n bo arr tx log builder msg fence first:
startup_stack s child rec ->w2n child<=w2n parent ->suspended_operand_stack s parent ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
let u:=switch_parent s parent previous in
startup_stack u parent previous /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(_ & _ & Empty & base0 & sp0 & cap0 & fp & top & _ & _ & _ & _ & _ & _ & _ & T & P & Low & Ord & High) Above
(base & sp & cap & A & B & C & Bounds & Cap & Floor & Roof) Ix u.
assert(Keys:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros key Ev Cur;unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- split;[unfold active_child,u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold empty_word in *;rewrite Keys by discriminate;exact Empty|].
exists base,sp,cap,fp,top;rewrite !Keys by discriminate;repeat split;try assumption;try lia.
- apply(lookup_handles_heap_words s u _ _ _ _ _ _ _ _ _ _ _ _ Ix);try reflexivity.
intros key [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.



Import Qzf4f Qzf54 Qz206 Qz2df Qz207 Qz2c4 Qz47d Qz274 Qz2dc Qz1e3.
End Qz121e.

Module Qz121f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.

Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473.
Import Qz476 Qz478 Qz477 Qz472.
Import Qzf4e Qz483 Qz475 Qz377.
Import Qz206 Qz207 Qzc7 Qz12c Qza0 Qzc4 Qz33d Qz8a Qzb1 Qz47d Qz481 Qz47e Qz479 Qz47f Qz280 Qz274 Qz275 Qz47c Qz1d0 Qzf Qz15 Qz482 Qz499 Qz203 Qz6f Qzeb Qzd Qz1dd.
Import Qz2e8 Qz36c Qz378 Qz36b Qz36a Qz2dc Qz352 Qz202.
Lemma finish_catch_body {F}(s t:state 64 F) exn:
code s=guest_table ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(function_body guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\state_frame t=state_frame u.
Proof.
intros C Err Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & b & ls & sh & rv & z & Args & L & Body & _ & ->).
cbn [child_catch extra.OPT_MMAP eval] in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(single_arg_word _ _ Shape) as [err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End Qz121f.

Module Qz1220.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz13b Qz422 Qzd5.
Import Qz1206 Qz1d2 Qz2c0 Qz129 Qz2d9 Qz11 Qz8a.
Import Qz1207.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\ forall len,eval s(child_gas_load 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len) in copied=0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+copied<=w2n rec.




Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run a High.
assert(Range:selected_output_range s 0 (w2n rec)).
{ exists size;split;[exact Size|intros len Read;destruct(Window len Read)as[Z|(base & off & Base & Off & W)]];
[now left|right;exists base,off;auto 7 using N.le_0_l]. }
pose proof(proj1(placed_basic _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
exact(selected_copy_frame s t 0 (w2n rec) C ltac:(lia) Range Run a (or_intror High)).
Qed.
End Qz1220.

Module Qz1221.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz314 Qz313 Qz256 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d Qz2d7.
Import Qza0.
Import Qz497 Qz121d Qzf0e Qzef0 Qz120c Qz11e9 Qzd9f Qz2d0 Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274 Qz1e3 Qz1dd Qz2ef.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207 Qz257 Qz96.





Import Qzfc5 Qz769 Qz1220.


Lemma empty_copy_range {F}(s:state 64 F) size (ev:word 64):
has_word s(strlit "out_size")size -> (size=n2w 0 \/eval s(child_gas_load 128)=Some(ValWord(n2w 0))) ->
selected_output_range s scratchStart(w2n ev).
Proof.
intros Size Empty;exists size;split;[exact Size|intros len Read;left].
destruct Empty as[->|E];[change(N.min 0 (w2n len)=0);apply N.min_0_l|rewrite E in Read;injection Read as <-;apply N.min_0_r].
Qed.

Import Qz49a Qz974 Qz499 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz49e Qz314.



Import Qz7ca.
End Qz1221.

Module Qz1222.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz256 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d Qz2d7.
Import Qza0.
Import Qz497 Qz121d Qzf0e Qzef0 Qz120c Qz11e9 Qzd9f Qz2d0 Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274 Qz1e3 Qz1dd.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207 Qz257 Qz96.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz2ef Qz1221 Qz314.
Lemma zero_retdata_index {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Len Run.
destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(G & Keep).
destruct Fr as(FloorEv & Limit & _);change(w2n ev+280<=2965299200)in Limit.
assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;rewrite G;exact Ev|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite G;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite G.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.
Lemma message_result_push_check p:p=failed_message_result \/p=cleanup_result ->
checked_effects(effect_function stack_effect 1)(message_result_push p)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Qz1222.

Module Qz1223.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d.
Import Qza0.
Import Qz497 Qz121d Qzf0e Qzef0 Qz120c Qz11e9 Qzd9f Qz2d0 Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz206 Qz274 Qz1e3 Qz1dd.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207 Qz96.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz2ef Qz1221 Qz314.
Import Qz2da Qz4a6 Qz258 Qz256 Qz257 Qz2d7 Qz12c Qz1222.
Definition failed_accounting:prog 64:=Seq child_merge_call refund_if_charged.
Definition accounting_helpers:=List.map strlit ["incorporate_child_on_error";"credit_state_gas_refund";"min"].
Definition accounting_slots:list N:=[64;72;184;192].
Example accounting_footprint_check:
forallb(bound_slot_routine(member_name accounting_helpers)accounting_slots)accounting_helpers=true /\
forallb(preserves_key(strlit "ev")4)accounting_helpers=true /\
bound_frame_writes(member_name accounting_helpers)accounting_slots failed_accounting=true /\checked_writes failed_accounting=true.
Proof. vm_compute;auto. Qed.
Lemma failed_accounting_key {F}(s t:state 64 F) r key:
code s=guest_table ->evaluate(failed_accounting,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run;refine(run_keeps_key key (member_name accounting_helpers) _ (failed_accounting,s) C _ r t Run);vm_compute;reflexivity.
Qed.
Lemma failed_accounting_frame {F}(s t:state 64 F) ev r:
code s=guest_table ->active_child s ev ->evaluate(failed_accounting,s)=(r,t) ->
forall a,(forall i,List.In i accounting_slots ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C E Run a Apart;destruct accounting_footprint_check as(Calls & Keys & Writes & Check).
assert(Sep:table_writes_separate failed_accounting s a)by(exact(bound_slots_separate _ _ _ _ _ _ C E (slot_globals_checked _ _ Keys)(bound_slot_calls_checked _ _ Calls) Writes Apart)).
exact(run_memory_cell failed_accounting s a C Sep (failed_accounting,s)(reached_root _ _) Check r t Run).
Qed.
Theorem failed_accounting_index {F}(s t:state 64 F) ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(failed_accounting,s)=(r,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (FloorEv & Limit & _) ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(failed_accounting_frame s t ev r(proj1 M)Ev Run)as Keep.
pose proof(failed_accounting_key s t r)as All;assert(Keys:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intro k;exact(All k(proj1 M)Run)).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;apply Keys.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.

Import Qz499 Qz49e.
Lemma cleanup_step_then {F} p q(s t:state 64 F) r:
@avoids_evm_error F p ->code s=guest_table ->evaluate(Seq p q,s)=(r,t) ->
(r=None \/exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros Safe C Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[o|]u]eqn:P;[|eauto].
injection Run as <- <-;destruct Flow as[Bad|(exn & [= ->])];[discriminate|exfalso;exact(Safe s u exn C P)].
Qed.



Import Qz7ca Qz1221 Qz1207 Qz274 Qz2dc Qz2ef.
End Qz1223.

Module Qz1224.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz13b Qz422 Qzd5.
Import Qz1206 Qz1d2 Qz2c0 Qz129 Qz2d9 Qz11 Qz8a.
Import Qz6f Qzeb Qzec Qzf9 Qz119 Qz19d Qzfb.






Import Qz280.







Import Qz1207.



Import Qz49a Qz499 Qz2d7 Qz49c Qz4a4 Qz274 Qz1ae Qz1e7.
Lemma copy_false_grade {F} g p q (s:state 64 F) k m:
eval s g=Some(ValWord(n2w 0)) ->source_work statement_steps(If g p q)s=Some k ->
source_work statement_steps q s=Some m ->k=1+operand_steps g+m.
Proof.
intros G W M;rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite G in W.
change(prefix_grade (statement_steps(If g p q))(work_layer statement_steps (source_work statement_steps) q s)=Some k)in W.
rewrite source_work_unfold in M;rewrite M in W;now injection W.
Qed.
End Qz1224.

Module Qz1225.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz313 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d.
Import Qza0.
Import Qz497 Qz121d Qzf0e Qzef0 Qz120c Qz11e9 Qzd9f Qz2d0 Qze74.
Import Qz121e Qz1219 Qzf0d Qz1218 Qz121f Qzf4f Qz47c Qz2dc Qz274 Qz1e3 Qz1dd.
Import Qz2d9 Qz47d Qzeeb Qz171 Qze14 Qzeec Qz487 Qz8a Qz197 Qz120e Qz488.
Import Qz1207 Qz96.
Import Qz973 Qz4a2 Qz4a4 Qz49c Qz2ef Qz1221 Qz314.
Import Qz2da Qz4a6 Qz258 Qz256 Qz257 Qz2d7 Qz12c Qz1222.
Import Qz1223 Qzf9 Qz6f Qzeb Qzec Qz206 Qz1224 Qz423 Qz972 Qz280 Qz1c4.




Definition length_guard:=Cmp Equal (Var Local(strlit "n"))(panLang.Const(n2w 0)):exp 64.
End Qz1225.

Module Qz1226.
Import alist.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz1208 Qz314 Qz1ae Qz1e7 Qz1225 Qz499 Qz4a2 Qz1c4.
Import Qz71e Qz171 Qz2c0.
Lemma returned_retdata_copy_length {F}(s t:state 64 F) len:mapped s ->has_word s(strlit "n")len ->
evaluate(retdata_copy,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "n"))=Some(ValWord len))in N;rewrite N in Args.
destruct(eval s(Var Local(strlit "dst")))as[av|]in Args;try discriminate Args;destruct(eval s(Var Local(strlit "p")))as[src|]in Args;try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in *;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(memcpy_unsigned_limit en z dst len rv M);[| |exact Call]end;
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma returned_retdata_body_length {F}(s t:state 64 F) len rv:mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(decide(len=n2w 0))as[->|NZ];[change(0<=heapEnd+31);lia|].
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0)))by(cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E.
apply(skipped_guard _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after retdata_capacity_test retdata_tail entry b rv (fun a b v Run=>falls_through_sound retdata_capacity_test eq_refl a b _ Run) Body)as(u & Grow & Tail).
destruct(seq_return_after retdata_copy retdata_publish u b rv (frame_statement_exit retdata_copy eq_refl) Tail)as(v & Copy & _).
apply(returned_retdata_copy_length u v len (mapped_preserved _ _ _ _ Grow M));[|exact Copy].
unfold has_word;rewrite(frame_slot_sound(strlit "n")retdata_capacity_test eq_refl entry u None Grow Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Theorem returned_message_retdata_length {F}(s t:state 64 F):mapped s ->evaluate(message_set_retdata,s)=(None,t) ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\ w2n len<=heapEnd+31.
Proof.
intros M E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & _).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;try discriminate Args.
destruct(eval s(child_gas_load 128))as[x|]eqn:N;try discriminate Args.
destruct(scalar_load_word _ _ _ N)as(len & ->);injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
exists len;split;[reflexivity|lazymatch type of Run with evaluate(_,?en)=_=>exact(returned_retdata_body_length en z len rv M eq_refl Run)end].
Qed.
End Qz1226.

Module Qz1227.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Import Qz171 Qz1209 Qz4a2 Qz1c4 Qzdfe.
Import alignment.
Import Qz120a Qz120f Qz120e Qz11e9 Qz11a8 Qzd81 Qzef0 Qz120c Qzf0e Qz36b.
Import Qz1212 Qz1210 Qz422 Qz3c6 Qza12.
Definition owned_return_buffer {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:=
exists hp old fresh warm dst cap,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
gas_cell s ev 144=Word dst /\gas_cell s ev 216=Word cap /\ w2n dst+w2n cap<=w2n hp /\
disjoint_cells (lookup_layout_cell bs tx msg ((old++fresh)++warm)) (overlaps_bytes(w2n dst)(w2n cap)).
Theorem allocated_owned_return_buffer {F}(s t:state 64 F) ev len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Floor & Roof & _) Ev Ix Len Cap Grow Fit Run.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & Layout).
pose proof(proj1 Layout)as(H & Ah & Lim & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev H Lim Floor ltac:(lia) Len Cap Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=grown_retdata_heap hp len)in *.
pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout))as Below.
exists stop,old,fresh,warm,hp,len;split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout);try assumption.
+ unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,grown_retdata_heap,heap_next;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Live;specialize(Below a Live);apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by lia;lia].
- split;[exact Ptr|split;[exact Alloc|split;[lia|intros a Live [_ Hit];specialize(Below a Live);lia]]].
Qed.
Lemma retdata_parent_read {F}(s:state 64 F) ev i w:
mapped s ->frame_record ev ->active_child s ev ->List.In i [144;216] ->gas_cell s ev i=Word w ->
eval s(gas_load(strlit "ev")i)=Some(ValWord w).
Proof. intros M Fr Ev I Mem;apply(frame_slot_read s ev i w Ev);[apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[]]];reflexivity || lia|exact Mem]. Qed.
Theorem reused_owned_return_buffer {F}(s t:state 64 F) ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->
owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->gas_cell s ev 216=Word cap ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
startup_stack t ev rec /\ owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr (Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High)
(hp & old & fresh & warm & dst & saved & Layout & Dst & Size & Room & Disj) Len SC NZ Reuse Fit Run.
rewrite SC in Size;injection Size as <-.
pose proof(proj1 Layout)as(H & Al & Lim & _);pose proof Fr as(Floor & Roof & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len
(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) SC)
(retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Reuse Fit ltac:(lia) Run W)as(_ & Keys & Count & Words).
assert(Cells:forall i,List.In i [8;16;232;144;216] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Words;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- exists hp,old,fresh,warm,dst,cap;split;[|rewrite (Cells 144 ltac:(cbn;tauto)),(Cells 216 ltac:(cbn;tauto));tauto].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption;try apply Keys.
+ unfold heap_ptr_at;rewrite Keys;exact H.
+ lia.
+ intros a Live;apply Words.
* specialize(Disj a Live);unfold overlaps_bytes in Disj;lia.
* intro Eq;subst a;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) _ Live)as Below.
rewrite frame_slot_offset in Below by lia;lia.
Qed.
End Qz1227.

Module Qz1228.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Import Qz171 Qz1209 Qz4a2 Qz1c4 Qzdfe.
Import alignment.
Import Qz120a Qz120f Qz120e Qz11e9 Qz11a8 Qzd81 Qzef0 Qz120c Qzf0e Qz36b.
Theorem fresh_retdata_index {F}(s t:state 64 F) ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Floor & Roof & Al) ((Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High) & Ix) Len Size Grow Fit Run.
pose proof Ix as (((hp & old & fresh & warm & H & AH & Lim & _) & _) & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev H Lim Floor ltac:(lia) Len Size Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=grown_retdata_heap hp len)in *.
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;apply Words;[right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys,FLOOKUP_UPDATE|split;[now rewrite Keys,FLOOKUP_UPDATE|split;[exists empty;now rewrite Keys,FLOOKUP_UPDATE|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys,!FLOOKUP_UPDATE;tauto.
- apply(growing_lookup_handles s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop Ix).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
constructor;try assumption.
+ unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,grown_retdata_heap,heap_next;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Below;apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by lia;lia].
Qed.
End Qz1228.

Module Qz1229.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Import Qz171 Qz1209 Qz4a2 Qz1c4 Qzdfe.
Import alignment.
Import Qz120a Qz120f Qz120e Qz11e9 Qz11a8 Qzd81 Qzef0 Qz120c Qzf0e Qz36b.
Import Qz1212 Qz1210 Qz422 Qz3c6 Qza12.
Import Qz1226 Qz1227 Qz1228 Qz1222 Qz2c0.
Definition ready_message_retdata {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
forall len cap,eval s(child_gas_load 128)=Some(ValWord len) ->gas_cell s ev 216=Word cap ->len<>n2w 0 ->
w2n len<=w2n cap ->owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first.
Theorem returning_retdata_index {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(message_set_retdata,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\
(eval s(child_gas_load 128)<>Some(ValWord(n2w 0)) ->owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros M Fr I Ready Run;destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ];[split;[exact(zero_retdata_index s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Run)|tauto]|].
destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr (proj1(proj1 I)) ltac:(cbn;auto) Capacity)as Cap.
pose proof(Ready _ _ Len Capacity NZ)as Reuse.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
- split;[exact(fresh_retdata_index s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Cap Grow Fit Run)|intro;exact(allocated_owned_return_buffer s t ev len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1(proj1 I)) (proj2 I) Len Cap Grow Fit Run)].
- specialize(Reuse Within).
destruct(reused_owned_return_buffer s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1 I) Reuse Len Capacity NZ Within Fit Run)as(Stack & Own).
split;[split;[exact Stack|destruct Own as(hp & old & fresh & warm & dst & cap' & Layout & _);exact(proj2 Layout)]|auto].
Qed.
End Qz1229.

Module Qz122a.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Import Qz171 Qz1d9 Qz1156 Qzfc7 Qz97b.
Fixpoint returning_suffix (p:prog 64):prog 64:=match p with
| Seq a (panLang.Return _ as b)=>Seq a b
| Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_suffix q
| _=>p end.
Fixpoint returning_prefix (p:prog 64):bool:=match p with
| Seq _ (panLang.Return _)=>true
| Seq a q=>falls_through a && returning_prefix q
| Dec _ _ _ q|DecCall _ _ _ _ q=>returning_prefix q
| _=>true end.
End Qz122a.

Module Qz122b.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz2c8 Qz2bb.
Import Qz1e.
Import Qz2ce Qz371 Qz2d0.
Import Qz2c6 Qz2d2 Qz2d1 Qz258.
Import Qz372 Qz18e.
Import Qzfc8 Qzfc5 Qz97b ProtectedGlobal Qz769 Qzaf.
Import Parameters.
Import Qz122a Qz1229.


Import Qz11bf Qzda3 Qzee5.


Lemma zero_capacity_ready {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
gas_cell s ev 216=Word(n2w 0) ->ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Zero len cap _ Cap NZ Le;rewrite Zero in Cap;injection Cap as <-;change(w2n len<=0)in Le;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia. Qed.
End Qz122b.

Module Qz122c.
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
Import Qzd Qzf Qzb Qzc4 Qz12a Qz12c Qz9c Qzc7 Qz136 Qzd9f Qz1e2 Qz22 Qz1e Qz6f Qzeb Qz422 Qzd5 Qz19d Qz1c6 Qz257 Qz258 Qz1ae Qzf9 Qz8e Qz11 Qz9d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qzec Qz99 Qz1205 Qz972 Qz19c Qzc4 Qzf9 Qzb0 Qz190 Qz1ad.
Import Qz96 Qz1208 Qz112 Qz9b Qz1a0.
Import Qz171 Qz1209 Qz4a2 Qz1c4 Qzdfe.
Import alignment.
Import Qz120a Qz120f Qz120e Qz11e9 Qz11a8 Qzd81 Qzef0 Qz120c Qzf0e Qz36b.
Import Qz1212 Qz1210 Qz422 Qz3c6 Qza12.
Import Qz1226 Qz1227 Qz1228 Qz1222 Qz2c0.
Import Qz423 Qz1229 Qz122a Qz122b Qz1d0 Qz8a Qzd9 Qz973.
Definition valid_return_buffer {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:=
gas_cell s ev 216=Word(n2w 0) \/owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first.
Lemma valid_ready {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Z|O];[now apply zero_capacity_ready|intros len cap N C NZ Fit;exact O]. Qed.
Lemma empty_retdata_capacity_body {F}(s t:state 64 F) ev rv:
active_child s ev ->has_word s(strlit "n")(n2w 0) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->gas_cell t ev 216=Word(n2w 0).
Proof.
intros Ev N E.
lazymatch type of E with evaluate(?p,s)=_=>let code:=eval cbn[function_body guestFn_set_retdata body]in p in change(evaluate(code,s)=(Some(panSem.Return rv),t))in E end.
destruct(guarded_returns s t _ clear_return_data _ rv eq_refl E)as(w & Test & Path);rewrite(zero_guard_local _ _ _ _ N Test)in Path.
change(evaluate(clear_return_data,s)=(Some(panSem.Return rv),t))in Path;rewrite clear_return_shape in Path.
destruct(return_after_store _ _ _ _ _ _ Path)as(u & U & R);destruct(return_after_store _ _ _ _ _ _ R)as(v & V & Last).
destruct(return_after_store _ _ _ _ _ _ Last)as(z & Z & End);apply return_zero_state in End;subst t.
destruct(store_keeps_bindings _ _ _ _ U)as(_ & Gu);destruct(store_keeps_bindings _ _ _ _ V)as(_ & Gv).
assert(Ev':active_child v ev)by(unfold active_child;rewrite Gv,Gu;exact Ev).
destruct(stored_word v z _ (panLang.Const(n2w 0)) _ (n2w 0)(gas_address_eval _ _ ev 216 Ev')eq_refl Z)as(_ & Cell & _);exact Cell.
Qed.
Lemma zero_result_capacity {F}(s t:state 64 F)ev:
code s=guest_table ->active_child s ev ->eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->
evaluate(message_set_retdata,s)=(None,t) ->gas_cell t ev 216=Word(n2w 0).
Proof.
intros C Ev N E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(empty_retdata_capacity_body en z ev rv Ev eq_refl Run)end.
Qed.
Theorem returning_valid_buffer {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ix V E;destruct(returning_retdata_index s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ V) E)as(It & Own).
split;[exact It|destruct(classic(eval s(child_gas_load 128)=Some(ValWord(n2w 0))))as[Zero|NZ];[left;exact(zero_result_capacity _ _ ev(proj1 M)(proj1(proj1 Ix))Zero E)|right;exact(Own NZ)]].
Qed.
End Qz122c.

Module Qz122d.
Import Base Classical.
Import words.
Import panSem.
Import Qz3c6 Qz769.
Open Scope N_scope.
Definition suspended_output_cells(parent rec:word 64):footprint:=fun a=>
(exists i,List.In i [32;216] /\a=(parent+n2w i)%w) \/ (exists i,List.In i [48;72;80] /\a=(rec+n2w i)%w).
Definition suspended_output(parent rec:word 64):heap_assertion.
Proof.
refine {|cells:=suspended_output_cells parent rec;
holds:=fun m=>m(parent+n2w 216)%w=Word(n2w 0) /\w2n(load_table m rec 48)<=w2n parent /\
(load_table m rec 80=n2w 0 \/w2n(load_table m rec 72)+w2n(load_table m rec 80)<=w2n(load_table m parent 32))|}.
intros m n Same H.
assert(P:forall i,List.In i [32;216] ->n(parent+n2w i)%w=m(parent+n2w i)%w)by(intros i I;apply Same;left;exists i;auto).
assert(R:forall i,List.In i [48;72;80] ->n(rec+n2w i)%w=m(rec+n2w i)%w)by(intros i I;apply Same;right;exists i;auto).
unfold load_table in *;rewrite !P,!R by(cbn;auto);exact H.
Defined.
End Qz122d.

Module Qz122e.
Import Base Classical.
Import words.
Import panSem.
Import Qz3c6 Qz965 Qzf76 Qz362 Qz96 Qz136 Qz122c.
Open Scope N_scope.
Import Qz122d.
Definition suspended_output_cells:=Qz122d.suspended_output_cells.
Definition suspended_output:=Qz122d.suspended_output.
Lemma suspended_output_valid {F}(s:state 64 F)parent rec bs pl rows n bo arr tx log builder msg fence first:
holds(suspended_output parent rec)(memory s) ->valid_return_buffer s parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Zero _];left;exact Zero. Qed.
Lemma suspended_cells_outside child parent rec:
frame_record parent ->frame_record child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
forall addr,cells(suspended_output parent rec)addr ->handler_outside child rec addr.
Proof.
intros (_ & End & _) (_ & Endc & _) Gap Above addr [(i & In & ->)|(i & In & ->)].
- change(w2n parent+280<=2965299200)in End;assert(Small:i<280)by(destruct In as[<-|[<-|[]]];lia).
assert(High:w2n child+280<=w2n(parent+n2w i)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[intros j J;apply above_field_disjoint;[exact High|repeat destruct J as[<-|J];try contradiction;lia]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite (frame_slot_offset rec 32)in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(band_slot_outside child rec rec i Gap).
+ change(w2n child+280<=2965299200)in Endc;change(dimword 64)with 18446744073709551616;lia.
+ now left.
+ destruct In as[<-|[<-|[<-|[]]]];lia.
+ destruct In as[<-|[<-|[<-|[]]]];lia.
Qed.
Theorem suspended_output_frame {F}(s t:state 64 F) child parent rec:
frame_record parent ->frame_record child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall addr,handler_outside child rec addr ->memory t addr=memory s addr) ->
holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
intros P C Gap Above Keep;apply holds_local;intros a Own;apply Keep;exact(suspended_cells_outside child parent rec P C Gap Above a Own).
Qed.
End Qz122e.

Module Qz122f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz4fb Qz4f9 Qz18e Qz4c7 Qzaf Qz2ce Qz96.
Import Qza1 Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc Qz9c Qz9d Qz36b Qz190.
Import Qzef0 Qz122e Qzf0c.
Definition bank_excludes_record {F}(s:state 64 F) (child rec:word 64):=
exists base cap top,gas_cell s child 8=panSem.Word base /\gas_cell s child 232=panSem.Word cap /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\w2n top<=w2n rec /\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Lemma bank_exclusion_data {F}(x y:state 64 F)child rec:
memory_globals y=memory_globals x ->bank_excludes_record x child rec ->bank_excludes_record y child rec.
Proof. intros Eq (base & cap & top & B & C & T & G);exists base,cap,top;unfold gas_cell in *;rewrite(f_equal fst Eq:memory y=memory x),(f_equal snd Eq:globals y=globals x);auto. Qed.
Theorem opening_bank_excludes_record {F}(s t:state 64 F)parent kind msg fp sp len ret:
mapped s ->empty_word s ->active_child s parent ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\bank_excludes_record t child rec.
Proof.
intros M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run.
destruct(frame_open_operand_stack s t parent kind msg fp sp len ret M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run)
as(child & rec & base & -> & Active & Rc & (f & top & Fptr & T & Order & Bound) & Below & Bank & End & Ptr & Height & Cap).
exists child,rec;split;[reflexivity|split;[exact Rc|exists base,(n2w 32),top;auto 7]].
Qed.
Lemma room_push_bank_fields {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap.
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
unfold gas_cell in *;rewrite Mem,Globals,Gl;auto.
Qed.
End Qz122f.

Module Qz1230.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.




Import Qz863.

Import Qzda2 Qz876 Qz999.
Import Qze95 Qzb12 Qz4b2.


Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Import Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0.
Import Qz378 Qz37a.
Import Qz26 Qz1e2.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz789 Qz796.
Import Qz79a Qz79b Qz799.
Import Qz1df.
Import Qz79c Qz79d Qz7a1.
Import Qz7a2 Qz7a3.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz864 Qz870 Qz869 Qz873 Qz875 Qzaf.
Import Qz4db Qz4a1 Qz49f Qz49e.
Import Qz7ca Qz7ad Qz2ca Qz788 Qz1ee Qza2.
Import Qzebf Qz4f8 Qz3c6 Qzde1 Qzddf.
Import Qz30c Qz312 Qz2c1 Qz311 Qz1d1 Qz324 Qz9eb Qzec0 Qzd29 Qzec1 Qz3bb Qz2e3 Qz1e3.
Import Qz1a0 Qz209 Qz9b Qzdfd Qzd80 Qze0d Qz5dd Qz34e Qzd9f.
Import Qz34c Qz9d Qzedd Qz136 Qz86f Qz9f5 Qz96 Qz2d2 Qz340.
Import Qzf0c Qzf0e Qzda6 Qz4ae Qzecf.
Import Qz122f.
Theorem initialized_preparation_operand_bank input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec /\bank_excludes_record s child rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz15.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(returned_frame_open_length op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Run)as Len.
pose proof(open_preserves_arenas op z _ Mo Arena Run Logic.I)as Az.
destruct(opened_placed_stack op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & _);rewrite Ret in Ret';injection Ret' as <-.
destruct(opening_bank_excludes_record op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run)
as(c' & r' & Ret2 & Cur2 & Bank);rewrite Ret in Ret2;injection Ret2 as <-;rewrite C in Cur2;injection Cur2 as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|apply(bank_exclusion_data z s c rec);[exact(f_equal (@memory_globals _) End)|exact Bank]].
change(startup_stack(state_frame s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in *;rewrite <-(f_equal (@globals _ _) End:globals s=globals z);exact Es.
Qed.

Theorem initialized_preparation_stack input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec.
Proof.
intros D start U P At Time;destruct(initialized_preparation_operand_bank input ctxt s0 k lower s D U P At Time)
as(ev & rec & Fr & Lo & Gap & Stack & Bank);exists ev,rec;auto.
Qed.
End Qz1230.

Module Qz1231.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze76 Qze7d Qze7e Qze80 Qze81 Qze85 Qzd02 Qz350 Qz4b6.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qz7b0 Qzd9b Qz349 Qz348 Qz7b5.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea4 Qzde7 Qz3ba Qzde9 Qz79a Qz9f4 Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qzea3 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qz2ef Qzd9f.
Import Qzdea Qze8f Qzf11 Qzf1f Qzf32 Qzf2b Qz769.
Import Qz79c Qz37d Qzeaf Qze98 Qz9fa.
Import Qzeb7 Qzda6.
Import Qz115c Qz115d Qzef0 Qz873 Qz788 Qz257 ProtectedGlobal.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze76 Qze7d Qze7e Qze80 Qze81 Qze85 Qzd02 Qz350 Qz4b6.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qz7b0 Qzd9b Qz349 Qz348 Qz7b5.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz9f4 Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qzea3 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qz2ef Qzd9f.
Import Qzedb.
Import Qz115f.
Import Qz115c Qz115d Qzef0 Qz873 Qz788 Qz257 ProtectedGlobal.

Import Qz1160.
Import Qz11f8 Qz11f9 Qz11f0 Qz11e9.
Import Qz11fa Qz11fd.
Import Qz11ff.
Import Qz1204 Qz352 Qz787 Qz1230.
Theorem system_child_preparation_fields_gas input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists raised finish,journal_child_exit raised s finish t (ValWord child) /\(if raised then cell_nat s child 64<3000 else
(forall operand,has_word sys(strlit "target")operand ->gas_cell s msg 104=Word operand ->
gas_cell finish child 112=Word msg /\gas_cell finish msg 136=Word(n2w 0) /\(gas_cell finish msg 168=Word(n2w 1) \/(gas_cell finish msg 104=Word operand /\memory finish operand=memory s operand))) /\(forall rec,singleton_root s child rec ->singleton_root finish child rec) /\exists fee,(fee=0 \/fee=100 \/fee=3000) /\cell_nat finish child 64+fee=cell_nat s child 64 /\gas_cell finish child 192=gas_cell s child 192).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(journal_child_preparation_path s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit)].
{ exists false,s;split;[exact Skip|split].
{ intros operand _ Code;destruct Inputs as(ptr & _ & _ & _ & _ & _ & Flag & _);exact(conj Link(conj Flag(or_intror(conj Code eq_refl)))). }
split;[auto|];exists 0;split;[now left|split;[lia|reflexivity]]. }
exists raised,finish;split;[exact Exit|].
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from Qz15.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz15.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w).
{ intros f Choice;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Orders:forall j,List.In j [64;192] ->dispatch_order dispatch(child+n2w j)%w).
{ intros j J;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
destruct J as[<-|[<-|[]]];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_gas_result input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord 168(or_introl eq_refl)) Orders Eval)
as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame)Mem)).
assert(Out:memory finish=memory ended)by exact(f_equal (@memory _ _) End).
destruct raised.
{ change(cell_nat dispatch child 64<3000)in Result;unfold cell_nat,gas_cell in *;now rewrite <-In. }
destruct Result as(fee & C & Paid & Spill).
split.
{ intros operand Target Code.
assert(O:dispatch_order dispatch(child+n2w 112)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
assert(Gas:gas_cell dispatch msg 104=Word operand)by(unfold gas_cell;rewrite In;exact Code).
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval)as(Lk & Fg & Addr).
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval Target Gas)as Val.
destruct InputsE as(ptr & _ & _ & _ & _ & _ & Fl & _).
unfold gas_cell in *;rewrite Out;split;[exact Lk|split;[now rewrite Fg|]].
destruct Addr as[Dis|A];[now left|];destruct Val as[Dis|V];[now left|right;rewrite A,Gas,V,In;auto]. }
split.
{ intros rec (Es & Cr & Tag).
assert(Pr:reached Qz15.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root Prep).
destruct(initialized_preparation_stack input ctxt s0 k lower s D U' P' Pr ltac:(lia))as(ch & rc & _ & Low & Gap & Stack).
destruct Stack as(Ec & Cc & _);unfold active_child in *;rewrite Es in Ec;injection Ec as <-;rewrite Cr in Cc;injection Cc as <-.
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);reflexivity).
assert(O:dispatch_order dispatch y)by(exact(opened_record_order_at_dispatch start s depth dispatch lower child rec y M0 (declaration_base _ _ _ D) U' P' Pr ltac:(lia) Layout Visit Eq At Cr ltac:(lia))).
pose proof(system_dispatch_record_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) ltac:(lia) O Eval)as Held.
split;[rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun),Gl;exact Es|split].
- rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) depth finish _ (proj1 Md) PrepRun),Gl;exact Cr.
- unfold gas_cell;change(memory finish y=Word(n2w 0));rewrite Out,Held,In;exact Tag. }
exists fee;split;[exact C|split];unfold cell_nat,gas_cell in *;now rewrite Out,<-In.
Qed.
End Qz1231.

Module Qz1232.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qzc4 Qz12c Qz352 Qz787 Qz774.
Open Scope N_scope.
Lemma singleton_reflected_weight {F}(s:state 64 F) child rec:
singleton_root s child rec ->reflected_potential 1 s=Some(cell_nat s child 64+cell_nat s child 192+1+runnable_bit s child rec).
Proof.
intros(E & C & K);assert(Ch:spill_chain s child rec [(child,rec)])by(now constructor).
unfold reflected_potential,active_pointer;rewrite E,C;cbn [ValWord];rewrite(read_frames_complete _ _ _ _ Ch 1 ltac:(reflexivity));cbn [option_map];rewrite metered_value_eq;cbn[chain_weight List.fold_right];unfold frame_weight;cbn;now rewrite N.add_0_r.
Qed.
Lemma singleton_paid_debit {F}(s t:state 64 F)child rec initial fee:
singleton_root t child rec ->gas_cell s child 64=panSem.Word(n2w initial) ->initial<dimword 64 ->
gas_cell s child 192=panSem.Word(n2w 0) ->cell_nat t child 64+fee=cell_nat s child 64 ->
gas_cell t child 192=gas_cell s child 192 ->
exists value,reflected_potential 1 t=Some value /\initial+1<=value+fee<=initial+2.
Proof.
intros Root R Fit S Paid Spill;
pose proof(singleton_reflected_weight t child rec Root)as Pot;rewrite Pot;eexists;split;[reflexivity|].
unfold cell_nat in *;rewrite R,w2n_n2w,N.mod_small in Paid by exact Fit;rewrite Spill,S;change(w2n(n2w 0:word 64))with 0.
unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
End Qz1232.

Module Qz1233.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze76 Qze7d Qze7e Qze80 Qze81 Qze85 Qzd02 Qz350 Qz4b6.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qz7b0 Qzd9b Qz349 Qz348 Qz7b5.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qze13.
Import Qze9e.
Import Qz1154.
Import Qz1158 Qz1157 Qz787 Qz774.
Import Qz78a Qz1159 Qz1231 Qz35c Qz352 Qz1232 Qzed1.
Definition prepared_system_message {F}(sys last:state 64 F) frame msg:=
exists post target,reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post /\evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) /\
has_word sys(strlit "target")target /\w2n target<scratchStart /\w2n msg+176<=scratchStart /\gas_cell post frame 112=Word msg /\gas_cell post msg 136=Word(n2w 0) /\
(gas_cell post msg 168=Word(n2w 1) \/(gas_cell post msg 104=Word target /\memory post target=memory sys target)).
Theorem returning_system_prepared_meter input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists after last frame msg rec gas,
reached (function_body guestFn_process_unchecked_system_transaction)sys preparation after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
gas_cell after frame 112=Word msg /\singleton_root after frame rec /\frame_memory_budget after frame /\gas_cell after frame 64=Word(n2w 30000000) /\
gas_cell after frame 192=Word(n2w 0) /\reflected_potential 1 after=Some gas /\30000001<=gas<=30000002 /\
exists finish fee value,journal_child_exit false after finish last (ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\singleton_root finish frame rec /\reflected_potential 1 finish=Some value /\30000001<=value+fee<=30000002 /\spendable finish frame+fee=30000000 /\(forall post,reached (function_body guestFn_process_unchecked_system_transaction)sys prepared post ->
singleton_root post frame rec /\spendable post frame+fee=30000000) /\prepared_system_message sys last frame msg.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_process_gas input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder & target & Paid & Target & Operand & Code & Low & High & Site & Body & Name & Empty & Order & G & (fence & first & Warm) & Inputs & I & Out & Frame & _).
assert(Un:unpaired_releases_from Qz15.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words Qz15.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn (reached_trans _ _ _ _ _ _ At Site) Name Empty G Body ltac:(lia))
as(after & last & Tail & Exec & Ch & Layout & Packet & Link & Env & Active & h & Prefix & Handle).
assert(Room:w2n msg+176<=w2n h)by(exact(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
pose proof(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as Wa.
pose proof(system_recipient_inputs_frame en after msg bs h h Inputs Prefix Room)as ArgsA.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
assert(PaidA:gas_cell after msg 40=Word(n2w 30000000)).
{ unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(function_body guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_return_time _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(initialized_preparation_meter input ctxt s0 k after frame lower D Un Pn (reached_trans _ _ _ _ _ _ At Prep) ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m & rec & g & Fund & Msg & Root & Zero & Left & Spill & Iff & value & Pot & Rate).
rewrite Link in Msg;injection Msg as <-;change(gas_cell after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as <-.
exists after,last,frame,msg,rec,value;split;[exact Prep|split;[exact Exec|split;[exact Link|split;[exact Root|split;[apply(proj1 Iff);vm_compute;discriminate|]]]]].
split;[exact Left|split;[exact Spill|split;[exact Pot|split;[exact Rate|]]]].
destruct(system_child_preparation_fields_gas input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut) Layout Link Env ArgsA Wa (proj1 Order)(proj2 Order)(Handle fence first Warm) Exec)as(raised & finish & Exit & Normal).
destruct raised.
{ change(cell_nat after frame 64<3000)in Normal;unfold cell_nat in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup & Preserved & fee & F & Pay & S).
pose proof(Preserved rec Root)as Rt.
destruct(singleton_paid_debit after finish frame rec 30000000 fee Rt Left ltac:(change(30000000<18446744073709551616);lia) Spill Pay S)as(v & Pval & Total).
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold cell_nat in *;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
exists finish,fee,v;split;[exact Exit|split;[exact F|split;[exact Rt|split;[exact Pval|split;[exact Total|split;[exact Balance|]]]]]].
destruct Exit as(u & Path & Same & Up).
split.
{ intros post Visit;
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(u=post)by(exact(unique_system_prepared sys u post (path_code _ _ (proj1 M) _ _ At) (reached_trans _ _ _ _ _ _ Child Path) Visit));subst u.
split;[exact(singleton_root_frame finish post frame rec Same Rt)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Same:memory post=memory finish);exact Balance. }
destruct(Startup target Target ltac:(unfold gas_cell;rewrite Keep;[exact Code|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]))as(Lm & Flg & Miss).
assert(Heap:w2n bs<=w2n h). { pose proof G as(h0 & old & fresh & Ptr & _ & _ & Fit & FitTx & _);unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;lia. }
exists u,target;split;[exact(reached_trans _ _ _ _ _ _ Child Path)|split;[exact Up|split;[exact Target|split;[pose proof Warm as(hh & _o & _f & _w & Hw & _ & Bound & _);unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;change(w2n h<=scratchStart)in Bound;lia|split;[exact(proj1 Empty)|]]]]].
assert(Mu:memory u=memory finish)by exact(f_equal fst Same).
unfold gas_cell in *;rewrite Mu;split;[exact Lm|split;[exact Flg|]].
destruct Miss as[Dis|(Addr & Word)];[now left|right;split;[exact Addr|rewrite Word,Keep;[exact Operand|lia]]].
Qed.
End Qz1233.

Module Qz1234.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.
Import Qze13.
Import Qze9e.
Import Qz114c Qzb05.
Import Qz1233 Qz1158 Qz1157 Qz787 Qz774 Qzed1 Qz35c.
Theorem first_beacon_preparation_potential input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b first after last frame msg rec gas,
reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
(first=sys \/after_system_return beacon_args b after_beacon first sys) /\state_frame first=state_frame b /\(exists fin ret,evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin) /\
reached (function_body guestFn_process_unchecked_system_transaction)first preparation after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
gas_cell after frame 112=Word msg /\singleton_root after frame rec /\frame_memory_budget after frame /\gas_cell after frame 64=Word(n2w 30000000) /\
gas_cell after frame 192=Word(n2w 0) /\reflected_potential 1 after=Some gas /\30000001<=gas<=30000002 /\
exists finish fee value,journal_child_exit false after finish last (ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\singleton_root finish frame rec /\reflected_potential 1 finish=Some value /\30000001<=value+fee<=30000002 /\spendable finish frame+fee=30000000 /\(forall post,reached (function_body guestFn_process_unchecked_system_transaction)first prepared post ->
singleton_root post frame rec /\spendable post frame+fee=30000000) /\prepared_system_message first last frame msg.
Proof.
intros D start Root R Cut U P.
pose proof(evaluate_clock _ _ _ _ R)as Time.
destruct(initialized_beacon_block_instances input ctxt s0 k sys lower D Root ltac:(lia) U P)
as(b & first & bo & arr & pl & rows & n & bs & At & First & Frame & Phase & Journal & Input & KeyLo & Group).
assert(Returned:exists fin ret,evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin).
{ destruct Phase as[->|(ret & fin & tail & Run & _ & Eq & _ & Site)];[exists end_,rv;auto|].
exists fin,ret;split;[exact Run|pose proof(path_clock_bound _ _ _ _ Site);lia]. }
destruct Returned as(fin & ret & Run & Past).
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
destruct(returning_system_prepared_meter input ctxt s0 k first fin lower bs pl rows n bo arr ret D (reached_trans _ _ _ _ _ _ At First) U P Past Run ltac:(lia) B Group Floor KeyLo)
as(after & last & frame & msg & rec & gas & Fields).
exists b,first,after,last,frame,msg,rec,gas;split;[exact At|split;[exact First|split;[exact Phase|split;[exact Frame|split;[exists fin,ret;auto|exact Fields]]]]].
Qed.
End Qz1234.

Module Qz1235.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz4f8 Qz5dd Qz7ca Qz87a.
Import Qzee5 Qzda3 Qz1232 Qz340 Qz2e3 Qz312 Qz1d1 Qz2c1 Qz136 Qz96 Qz36b Qz352 Qz35c Qz774.
Theorem prepared_quiet_driver_budget {F}(post launch en mid head:state 64 F) ev rec ret fee budget:
mapped post ->empty_word launch ->mapped launch ->frame_record ev ->w2n rec+104<=w2n ev ->singleton_root post ev rec ->
spendable post ev+fee=budget ->caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
quiet_system_message launch ev ->state_frame en=state_frame launch ->evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->
state_frame head=state_frame mid -> singleton_root head ev rec /\spendable head ev+fee<=budget /\
exists n,reflected_potential 1 head=Some n /\n+fee<=budget+2.
Proof.
intros M Empty Ml Fr Gap Root Balance Path Q Entry Run Finish.
destruct Root as(Ev & Cur & Tag);destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data).
destruct(snapshot_effect _ _ _ (proj1 M) Cur Prefix)as(Gl & Keep).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Le:memory_globals launch=memory_globals z)by exact(eq_sym Data).
assert(G:globals launch=globals post)by(exact(eq_trans (f_equal snd Le)Gl)).
assert(Mem:forall a,a<>(rec+n2w 24)%w ->memory launch a=memory post a)by(intros a H;rewrite(f_equal fst Le:memory launch=memory z);exact(Keep a H)).
assert(RootL:singleton_root launch ev rec).
{ unfold singleton_root;rewrite G;split;[exact Ev|split;[exact Cur|unfold gas_cell;rewrite Mem;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]]]. }
assert(Cap:spendable launch ev=spendable post ev).
{ unfold spendable,cell_nat,gas_cell;rewrite !Mem;try reflexivity;intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Initial:Qz37b.root_credit launch ev rec (budget-fee)).
{ destruct RootL as(E & C & T);split;[exact(conj E(conj C(spill_root launch ev rec T)))|lia]. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ml).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Entry;exact Empty).
assert(Geo:separated_records ev rec [])by(split;[exact Fr|split;[exact Gap|intros f H;inversion H]]).
assert(Credit:Qz37b.root_credit mid ev rec (budget-fee)).
{ refine(frame_start_root_credit en mid ev rec ret _ Me Em Geo _ Run).
intros x z0 r Frame Done Body.
apply(root_credit_frame launch z0 ev rec _);[|exact Initial].
apply(quiet_prologue_data launch x z0 ev r Ml (proj1 RootL) Q (eq_trans Frame Entry));[intros ->;exact Done|exact Body]. }
destruct(root_credit_frame mid head ev rec _ (f_equal (@memory_globals F) Finish) Credit)as((Eh & Ch & Chain) & Bound).
inversion Chain;subst;try match goal with H:spill_chain _ _ _ [] |- _=>inversion H end.
assert(Single:singleton_root head ev rec)by(repeat split;assumption).
split;[exact Single|split;[lia|]].
rewrite(singleton_reflected_weight head ev rec Single);eexists;split;[reflexivity|].
unfold spendable in *;unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.

Theorem prepared_quiet_driver_credit {F}(post launch en mid head:state 64 F) ev rec ret fee:
mapped post ->empty_word launch ->mapped launch ->frame_record ev ->w2n rec+104<=w2n ev ->singleton_root post ev rec ->
spendable post ev+fee=30000000 ->caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
quiet_system_message launch ev ->state_frame en=state_frame launch ->evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->
state_frame head=state_frame mid -> singleton_root head ev rec /\spendable head ev+fee<=30000000 /\
exists n,reflected_potential 1 head=Some n /\n+fee<=30000002.
Proof. exact(prepared_quiet_driver_budget post launch en mid head ev rec ret fee 30000000). Qed.
End Qz1235.

Module Qz1236.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz951 Qz78a.
Import Qz4f8 Qz5dd Qz7ca Qz87a.
Import Qzee5 Qzda3 Qz1232 Qz340 Qz2e3 Qz312 Qz1d1 Qz2c1 Qz136 Qz96 Qz36b Qz352 Qz35c Qz774.
Import Qzb05.
Import Parameters.
Lemma snapshot_quiet_message {F}(post launch:state 64 F) child rec msg target:
code post=guest_table ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->
caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
gas_cell post child 112=panSem.Word msg ->gas_cell post msg 136=panSem.Word(n2w 0) ->
(gas_cell post msg 168=panSem.Word(n2w 1) \/gas_cell post msg 104=panSem.Word target) ->
(memory launch target=memory post target ->installed_index_miss launch target) ->quiet_system_message launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices Test.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data);destruct(snapshot_effect _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply frame_slot_offset;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->gas_cell launch msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;apply Heap;rewrite frame_slot_offset by lia;lia. }
assert(L:gas_cell launch child 112=panSem.Word msg).
{ unfold gas_cell;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia]. }
destruct Choices as[Dis|Code].
- destruct(gas_cell launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qz1236.

Module Qz1237.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.

Import Qz248 Qz34e.
Import Qz10f9 Qz342.
Import Qz1149 Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz10fa.
Import Qz3ba Qz2c4.
Import Qz1159 Qz33f.
Lemma unique_system_site_outside {F} outside mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p s
(marked_focused mark outside Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside Closed root sys p t C Safe B Live) Hit)).
Qed.
Definition driver_mark(p:prog 64):=match p with Dec k One (panLang.Const _) (Seq (While _ (Dec d One _ (Seq (If _ _ _) _))) _) => bool_decide(k=strlit "go") && bool_decide(d=strlit "done")|_=>false end.
Definition outside_driver:=outside_names(map strlit ["run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++above_system).
Example driver_unique_tables:
forallb(excluded_entry driver_mark outside_driver)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_driver {F}(sys s t:state 64 F):
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_run_frames) s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_run_frames) t ->s=t.
Proof. destruct driver_unique_tables as(A & B & C);exact(unique_system_site_outside outside_driver driver_mark (function_body guestFn_run_frames) sys s t A B C eq_refl). Qed.
End Qz1237.

Module Qz1238.
Import Qze8c Qzd9f Qz2d0 Qzda3.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.
Import Qze13.
Import Qze9e.
Import Qzb05.
Import Qz1233 Qz1158 Qz1157 Qzed1.
Import Qz1234 Qz1235 Qz1236 Qzede Qz312 Qz2e3 Qz340 Qz822 Qz377 Qzee6 Qz114c Qz35c Qz774 Qz37a Qz787 Qz136 Qz24e.
Theorem first_beacon_funded_driver input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b first head done_ ret frame rec fee n,reached Qz15.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\(first=sys \/clock sys<clock first) /\reached(function_body guestFn_process_unchecked_system_transaction)first driver head /\
evaluate(driver,head)=(Some(panSem.Return ret),done_) /\singleton_root head frame rec /\(fee=0 \/fee=100 \/fee=3000) /\
spendable head frame+fee<=30000000 /\reflected_potential 1 head=Some n /\n+fee<=30000002 /\funded_root head.
Proof.
intros D start Sys Run Cut U P.
destruct(first_beacon_preparation_potential input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)
as(b & first & after & last & frame & msg & rec & gas & At & First & Phase & Frame & (fin & rv0 & Exec & Time) & Prep & Child & _ & _ & _ & _ & _ & _ & _ &
finish & fee & value & _ & Fee & _ & _ & _ & _ & Paid & post & target & Post & Up & Target & Ptr & MsgFit & Link & Flag & Choice).
pose proof(reached_trans _ _ _ _ _ _ At First)as System;pose proof(reached_trans _ _ _ _ _ _ System Post)as Rp.
destruct(Paid post Post)as(Root & Balance).
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared post) Up)as(launch & launch_exit & Path & Go & _ & End).
pose proof(reached_trans _ _ _ _ _ _ Rp Go)as Ru.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Ru)as Ms.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data).
destruct(snapshot_effect _ _ _ (proj1 Mp)(proj1(proj2 Root))Prefix)as(G & _).
assert(Gl:globals launch=globals post)by(exact(eq_trans(eq_sym(f_equal snd Data))G)).
assert(Ev:active_child launch frame)by(unfold active_child;rewrite Gl;exact(proj1 Root)).
assert(Cur:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gl;exact(proj1(proj2 Root))).
assert(U':unpaired_releases_from Qz15.entry_call start(lower+1))by(intros p a f args q ls sh Pair R Here Enter T Aren;exact(U p a f args q ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz15.entry_call start(lower+1))by(intros tag a sp fp R T;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go))as Tu;rewrite Exec,End in Tu;cbn[snd]in Tu.
destruct(initialized_launch_record input ctxt s0 k lower launch frame D U' P' Ru ltac:(pose proof(evaluate_clock _ _ _ _ End);lia) Ev)as(rc & Fr & Cr & Low & Gap).
rewrite Cur in Cr;injection Cr as <-.
assert(Room:w2n frame+280<=dimword 64)by(pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Q:quiet_system_message launch frame).
{ destruct Choice as[Disabled|(Address & Kept)].
- destruct(before_mark_state _ _ _ _ _ Path)as(u & Step & EndU);destruct(snapshot_effect _ _ _ (proj1 Mp)(proj1(proj2 Root))Step)as(_ & Keep).
assert(L:forall i,i<=168 ->gas_cell launch msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;rewrite <- (f_equal fst EndU:memory u=memory launch);apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
assert(Cell:gas_cell launch frame 112=Word msg).
{ unfold gas_cell;rewrite <- (f_equal fst EndU:memory u=memory launch),Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia]. }
destruct(gas_cell launch msg 104)as[w]eqn:A;exists msg,w;split;[exact Cell|split;[rewrite L by lia;exact Flag|split;[exact A|right;right;rewrite L by lia;exact Disabled]]].
- apply(snapshot_quiet_message post launch frame rec msg target (proj1 Mp)(proj1(proj2 Root)) Low Gap Room MsgFit Ptr Path Link Flag (or_intror Address)).
intros Same;apply(first_beacon_operand_frame input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) U P process_launch_tail launch Ru);now rewrite Same,Kept. }
destruct(returning_sequence start_call driver_tail launch launch_exit _ eq_refl End)as(next & Call & Tail).
destruct(returning_local_call launch next None _ _ Call)as(p & ls & sh & startup_ret & mid & Ent & Body & FrameEnd & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock launch))in *.
assert(Ren:reached process_launch_tail launch (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail launch driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next launch_exit _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & driver_end & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail launch driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(installed_frame_words input ctxt s0 k _ _ launch(strlit "evm_empty") D Ru ltac:(cbn;auto))as Empty.
destruct(prepared_quiet_driver_credit post launch en mid head frame rec _ fee Mp Empty Ms Fr Gap Root Balance Path Q eq_refl Body FrameEnd)as(Rh & Budget & n & Pot & Max).
assert(Order:first=sys \/clock sys<clock first).
{ destruct Phase as[Eq|(r0 & f0 & t0 & Run0 & _ & T0 & _ & Later)];[now left|right].
pose proof(path_clock_bound _ _ _ _ Later)as C0.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go) Rhead))as C1.
change(evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return r0),f0))in Run0;rewrite Run0,Dr in C1;cbn [snd] in C1.
pose proof(evaluate_clock _ _ _ _ Dr)as C2.
pose proof(path_clock_bound _ _ _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go) Step))as C3.
destruct Enter as(_ & _ & _ & Nz);
assert(Ch:clock head=clock next-1)by reflexivity;lia. }
exists b,first,head,driver_end,out,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go) Rhead)|split;[exact Dr|split;[exact Rh|split;[exact Fee|split;[exact Budget|split;[exact Pot|split;[exact Max|]]]]]]]]]].
destruct Rh as(Eh & Ch & Kind);exists frame,rec;split;[exact Eh|split;[exact Ch|split;[exact Kind|unfold spendable in Budget;lia]]].
Qed.

Import Qz1237.
Theorem first_beacon_driver_entries input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b first frame rec fee n,reached Qz15.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\ (first=sys \/clock sys<clock first) /\ (fee=0 \/fee=100 \/fee=3000) /\
(exists head,reached(function_body guestFn_process_unchecked_system_transaction)first driver head) /\
forall h,reached(function_body guestFn_process_unchecked_system_transaction)first driver h ->
singleton_root h frame rec /\ spendable h frame+fee<=30000000 /\reflected_potential 1 h=Some n /\n+fee<=30000002 /\funded_root h.
Proof.
intros D start Sys Run Cut U P.
destruct(first_beacon_funded_driver input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)
as(b & first & head & done_ & ret & frame & rec & fee & n & At & First & Order & Head & Dr & Root & Fee & Paid & Pot & Max & Fund).
exists b,first,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact Fee|split;[now exists head|]]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At First))as Mf.
intros h H;rewrite(unique_system_driver first h head (proj1 Mf) H Head);exact(conj Root(conj Paid(conj Pot(conj Max Fund)))).
Qed.
End Qz1238.

Module Qz1239.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz15 Qz11d Qz11c Qz139 Qz876 Qz479 Qz95f Qz8e2 Qz757 Qz0 Qz94f.
Open Scope N_scope.
Import Qz377.
Import Qz999.
Import Qzd Qzf Qz99b Qz1e Qz71c Qz751 Qz73f Qz26 Qz45f Qz87a Qz87e Qz7cd Qzaf Qz207 Qz932 Qz89b Qz8b6 Qz8d4 Qz885 Qz8c0 Qz8ca Qz746.


Import Qz111c.
Import Qz1238 Qz1d0 Qz7ca Qz7ad Qz774 Qz782 Qz1e3 Qz2c4.
Definition first_system_head {F}(start:state 64 F) lower(h:state 64 F):=exists sys last ret,
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
(forall other,reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)other ->clock other<=clock sys) /\
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),last) /\lower<=clock last /\
reached(function_body guestFn_process_unchecked_system_transaction)sys driver h.
End Qz1239.

Module Qz123a.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1026 Qz255 Qzfe Qz1b8 Qz15 Qz1dd Qz1d0 Qzf Qzd Qz1e Qz11 Qzc7 Qz1e2 Qz9b Qz9c9.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_copy_keeps_older_words {F}(s t:state 64 F) de se ne dst n:
mapped s ->eval s de=Some(ValWord dst) ->eval s ne=Some(ValWord n) ->
w2n dst+w2n n<=w2n heap_limit ->
evaluate(discard "memcpy"[de;se;ne],s)=(None,t) ->
globals t=globals s /\
forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros Map Destination Length Room Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & last & Args & Lookup & Copy & _ & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Enter:entry_call s(strlit "memcpy")[de;se;ne]body ls sh).
{ exists args;split;[exact Args|split;[exact Lookup|]].
exact(returned_discard_has_clock _ _ _ _ Run). }
pose proof Lookup as CodeLookup;rewrite(proj1 Map)in CodeLookup.
assert(Frame:globals last=globals s).
{ exact(copy_globals_env (strlit "memcpy") eq_refl args body ls sh CodeLookup en last _ (proj1 Map) Copy). }
split;[exact Frame|].
intros a Older.
assert(Avoid:memcpy_avoids s [de;se;ne]a).
{ intros d source len A;cbn[OPT_MMAP]in A;rewrite Destination,Length in A.
destruct(eval s se)as[v|]in A;[injection A as <- _ <-|discriminate A].
assert(w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity).
split;[lia|split;[lia|now left]]. }
pose proof(memcpy_summary s _ body ls sh a (proj1 Map) Enter Avoid)as SeparatedRanges.
assert(Check:table_routine 1(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(table_routine_sound body en a 1 (proj1 Map) SeparatedRanges _ _ _ _ _ Check CodeLookup
en last _ (reached_root _ _) Copy).
Qed.
End Qz123a.

Module Qz123b.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz123a Qz2e9 Qz2c1 Qza0 Qz1d1 Qz1d0 Qz1dd Qzf Qzd Qzb Qz1e Qz11 Qz1a0 Qz9b Qzb0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alignment.
Import Ast.
Import Qz579 Qz19a Qz19d Qz96 Qz30f.
Definition copied_words {F}(s t:state 64 F)(src dst:word 64) count:Prop:=
forall i,i<count ->memory t(dst+n2w(8*i))%w=memory s(src+n2w(8*i))%w.
Theorem returning_word_copy_allocation {F}(s t:state 64 F) key de se tail hp src count ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->eval s de=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
(forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))se=Some(ValWord src)) ->
evaluate(DecCall key One(strlit "alloc")[de](Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord next)) /\locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u src hp count /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Map Heap Limit Al As Before Cap Len Size Source Run next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(heap_alloc_return (set_locals ls(dec_clock s)) allocated n value (proj1 Map) Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(returning_sequence (discard "memcpy"[Var Local key;se;de]) tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(returning_copy_keeps_older_words before u _ _ _ hp n Mb Destination Length ltac:(lia) Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))))by exact(eq_trans Frame Globals).
rewrite Len in Nval;injection Nval as <-.
assert(Sz:w2n(@n2w 64 (8*count))=8*count)by(rewrite w2n_n2w;apply N.mod_small;lia). change(w2n hp+w2n(@n2w 64(8*count))<=w2n next)in Space;rewrite Sz in Space.
change(w2n next<=w2n heap_limit)in Top.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Domain & _ & Endian & _).
assert(Src:eval before se=Some(ValWord src))by(exact(Source allocated Memory Domain Endian)).
pose proof(order_slots_copy_call before u (Var Local key) se de src hp count (proj1 Mb) Destination Src Length Cap As Al Before
ltac:(pose proof(w2n_lt next);lia) Copy)as Image.
exists u,done_;split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split].
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[exact Gu|split;[rewrite(discard_call_locals _ _ _ _ Copy);reflexivity|split]]].
+ intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
+ split;[|exact(conj TailRun eq_refl)].
intros i I;specialize(Image(n2w i));rewrite w2n_n2w,N.mod_small in Image by lia;specialize(Image I).
rewrite !order_slot_offset,!w2n_n2w,!N.mod_small in Image by lia.
rewrite Image;exact(f_equal(fun m=>m(src+n2w(8*i))%w)Memory).
Qed.
End Qz123b.

Module Qz123c.
Import Base.
Import words.
Import panSem.
Import Qza12 Qz12c Qz1a0 Qzf12 Qz819 Qza0c Qz3c6 Qzd81 Qz96 Qz9b.
Import Ast.
Import mlstring.
Import string.
Import Qzf Qzd Qz84d Qz1a0 Qzd81 Qzb Qz1e Qz15.
Open Scope N_scope.
Definition separated_row_word (hp:word 64) r (word_address:word 64):=
let a:=table_arrays_at r in
exists base bytes,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp /\
table_outside_segment base bytes (table_address r)(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(Qza12.table_stride r) /\contained_word base bytes word_address.
Lemma separated_row_set_word {F}(en z:state 64 F)hp r key value ret w:
reusable_instance_ready en hp r ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->mapped en ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
separated_row_word hp r w ->memory z w=memory en w.
Proof.
intros Ready H Limit E T K V Run (base & bytes & Low & Size & Top & Apart & Own).
exact(reusable_set_segment en z hp r key value ret Ready H Limit E T K V Run base bytes w Low Size Top Apart Own).
Qed.
Lemma owned_row_slot hp r owns base bytes off:
apart_from owns r ->owns base bytes ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(hp:word 64) ->
off+8<=bytes ->separated_row_word hp r (base+n2w off)%w.
Proof.
intros Apart O Low Size Top Slot;exists base,bytes;split;[exact Low|split;[exact Size|split;[exact Top|split]]].
- exact(proj1(apart_as_segments owns r)Apart _ _ O).
- pose proof(w2n_lt hp);unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz123c.

Module Qz123d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qze68 Qze35 Qze32 Qzd8d Qz123c Qz819 Qza0c Qzd81 Qza12 Qz432 Qz7f5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma cache_heap_advance {F}(s:state 64 F)hp next row:
truncate_row s hp row ->w2n hp<=w2n next ->truncate_row s next row.
Proof.
intros((B & Width & Wide & Contents) & Links) Grow;split;[split;[exact B|split;[exact Width|split;[exact Wide|]]]|exact Links].
exact(reusable_contents_frame s s hp next _ _ _ (table_lanes row)_ Contents Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma moved_cache_separation {F}(t:state 64 F)hp stop row nodes ord w:
reusable_instance_ready t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
separated_row_word hp row w ->separated_row_word stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow (base & bytes & Low & Sz & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[exact Sz|split;[lia|split;[|exact Own]]]].
unfold table_outside_segment;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold segment_apart;repeat split;left;lia.
Qed.
End Qz123d.

Module Qz123e.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition cache_copy_arrays:=match function_body guestFn_htab_copy with
|Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ q)))=>q|_=>Skip end.

Theorem returned_cache_header {F}(s t:state 64 F) tab hp cap stride ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 tab ->w2n tab+88<=w2n hp ->
has_word s(strlit "t")tab ->leaf_table_slot s tab 80 (n2w cap) ->leaf_table_slot s tab 8 (n2w stride) ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w 88)in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+88<=w2n next<=w2n heap_limit /\
has_word u(strlit "t")tab /\has_word u(strlit "n")hp /\
has_word u(strlit "nodecap")(n2w cap) /\has_word u(strlit "stride")(n2w stride) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u tab hp 11 /\
evaluate(cache_copy_arrays,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H Lim Al At Older T [Dc C] [Ds S] Run next.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & Rest & ->).
change (eval s (Qz191.table_arg 80)=Some v) in Read.
rewrite(header_read_at s tab 80 _ T Dc C)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & prior & Read & Body & ->).
set(pre:=set_var(strlit "nodecap")(ValWord(n2w cap))s)in *.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
change (eval pre (Qz191.table_arg 8)=Some v) in Read.
rewrite(header_read_at pre tab 8 _ Tp Ds S)in Read;injection Read as <-.
set(en:=set_var(strlit "stride")(ValWord(n2w stride))pre)in *.
assert(Te:has_word en(strlit "t")tab)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tp).
destruct(returning_word_copy_allocation en prior (strlit "n")(Const(n2w 88))(Var Local(strlit "t"))
cache_copy_arrays hp tab 11 ret M H Lim Al At Older ltac:(vm_compute;reflexivity) eq_refl
ltac:(intros;reflexivity)
ltac:(intros;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te) Body)
as(u & last & Mu & Hu & Fit & Gu & Lu & Old & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[exact Fit|]]].
assert(Local:has_word u(strlit "t")tab /\has_word u(strlit "n")hp /\
has_word u(strlit "nodecap")(n2w cap) /\has_word u(strlit "stride")(n2w stride)).
{ unfold has_word;rewrite Lu;unfold en,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Tu & Nu & Cu & Su);exact(conj Tu(conj Nu(conj Cu(conj Su(conj Old(conj Image(conj Tail End))))))).
Qed.
End Qz123e.

Module Qz123f.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qz11 Qz191 Qzc4 Qz9c Qz9d Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition copy_component key off size tail:prog 64:=
DecCall key One(strlit "alloc")[size]
(Seq(discard "memcpy"[Var Local key;table_arg off;size])
(Seq(Store(increment(strlit "n")(n2w off))(Var Local key))tail)).

Theorem returned_copy_component {F}(s t:state 64 F) key off size tail hp tab hdr src count ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->w2n hdr+off+8<=w2n hp ->
key<>strlit "t" ->key<>strlit "n" ->has_word s(strlit "t")tab ->has_word s(strlit "n")hdr ->
leaf_table_slot s tab off src ->eval s size=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))size=eval s size) ->
evaluate(copy_component key off size tail,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
locals u=(locals s |+ (key,ValWord hp)) /\memaddrs u=memaddrs s /\
leaf_table_slot u hdr off hp /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a) /\
copied_words s u src hp count /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H L Al As Older Size Fit K J T N [Dom Cell] Len Same Run next.
assert(Read:forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))(table_arg off)=Some(ValWord src)).
{ intros z Mem D B;apply(header_read_at _ tab).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption.
- change(memaddrs z (tab+n2w off)%w);rewrite D;exact Dom.
- change(memory z (tab+n2w off)%w=Word src);rewrite Mem;exact Cell. }
destruct(returning_word_copy_allocation s t key size (table_arg off) _ hp src count ret M H L Al As Older Size Len Same Read Run)
as(x & last & Mx & Hx & Ext & Gx & Lx & Old & Image & Body & End).
destruct(returning_sequence (Store(increment(strlit "n")(n2w off))(Var Local key)) tail x last ret eq_refl Body)
as(u & StoreRun & Rest).
assert(Nx:has_word x(strlit "n")hdr).
{ unfold has_word;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
assert(Kx:has_word x key hp).
{ unfold has_word;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
destruct(stored_word x u _ (Var Local key) _ hp (increment_eval _ _ _ _ Nx) Kx StoreRun)as(D & W & Frame).
destruct(store_keeps_bindings _ _ _ _ StoreRun)as(Lu & Gu).
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
pose proof(proj1(evaluate_invariants _ _ _ _ Rest))as De.
change(memaddrs(state_frame t)=memaddrs s)in Dt;rewrite End in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
exists u,last;split;[exact(mapped_preserved _ _ _ _ StoreRun Mx)|split;[unfold heap_ptr_at;rewrite Gu;exact Hx|]].
split;[exact Ext|split;[congruence|split;[exact Du|split]]].
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ StoreRun));exact D|exact W].
- split;[intros;rewrite Frame by assumption;auto|split;[|exact(conj Rest End)]].
intros i I;rewrite Frame;[apply Image;exact I|intro Eq;apply(f_equal w2n)in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);fold next in Ext;lia);lia].
Qed.
End Qz123f.

Module Qz1240.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import extra.
Import Qz123e Qz123f Qz1b9 Qz1ae Qz9d Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Inductive component := key_array | node_array | order_array.
Definition component_name c:=strlit(match c with key_array=>"keys"|node_array=>"nodes"|order_array=>"order" end).
Definition component_offset c:N:=match c with key_array=>32|node_array=>40|order_array=>48 end.
Definition component_lanes lanes c:N:=match c with key_array=>lanes|node_array=>4|order_array=>1 end.
Definition component_width c:exp 64:=match c with key_array=>Var Local(strlit "stride")|node_array=>Const(n2w 32)|order_array=>Const(n2w 8) end.
Definition component_count cap lanes c:=(cap+1)*component_lanes lanes c.
Fixpoint copy_schedule cs:prog 64:=match cs with []=>panLang.Return(Var Local(strlit "n"))
|c::rest=>copy_component(component_name c)(component_offset c)(grow_amount(strlit "nodecap")(component_width c))(copy_schedule rest) end.
Lemma cache_array_schedule:cache_copy_arrays=copy_schedule[key_array;node_array;order_array].
Proof. reflexivity. Qed.
Definition copy_bindings {F}(s:state 64 F) tab hdr cap lanes:=
has_word s(strlit "t")tab /\has_word s(strlit "n")hdr /\has_word s(strlit "nodecap")(n2w cap) /\has_word s(strlit "stride")(n2w(8*lanes)).
Definition component_before {F}(s:state 64 F)(tab hp:word 64) cap lanes c src:=
leaf_table_slot s tab(component_offset c)src /\aligned 3 src /\w2n src+8*component_count cap lanes c<=w2n hp.
Definition component_effect {F}(s u:state 64 F)hdr hp cap lanes c src:=
let off:=component_offset c in let count:=component_count cap lanes c in
leaf_table_slot u hdr off hp /\copied_words s u src hp count /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a).
Theorem schedule_step {F}(s t:state 64 F) tab hdr hp cap lanes c cs src ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n hdr+88<=w2n hp ->
copy_bindings s tab hdr cap lanes ->component_before s tab hp cap lanes c src ->
evaluate(copy_schedule(c::cs),s)=(Some(panSem.Return ret),t) ->
let count:=component_count cap lanes c in let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\aligned 3 next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
copy_bindings u tab hdr cap lanes /\memaddrs u=memaddrs s /\component_effect s u hdr hp cap lanes c src /\
evaluate(copy_schedule cs,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H Al L Floor (T & Nn & C & S) (Slot & Asrc & Ext) Run count next.
assert(W:eval s(component_width c)=Some(ValWord(n2w(8*component_lanes lanes c))))by(destruct c;[exact S|reflexivity|reflexivity]).
pose proof(growth_amount_named s _ _ _ _ C W)as Length.
replace ((cap+1)*(8*component_lanes lanes c))with(8*count)in Length by(unfold count,component_count;nia).
assert(Max:8*count+32<dimword 64).
{ change(w2n heap_limit)with 2952790016 in L;change(dimword 64)with 18446744073709551616;fold count in Ext;lia. }
destruct(returned_copy_component s t (component_name c)(component_offset c) _ (copy_schedule cs) hp tab hdr src count ret
M H L Al Asrc Ext Max ltac:(destruct c;cbn[component_offset];lia)
ltac:(destruct c;discriminate) ltac:(destruct c;discriminate) T Nn Slot Length
ltac:(intros;destruct c;cbn[grow_amount component_name component_width eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity) Run)
as(u & last & Mu & Hu & Fit & Lu & D & Slot' & Keep & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[apply aligned_align|split;[exact Fit|]]]].
assert(B:copy_bindings u tab hdr cap lanes).
{ unfold copy_bindings,has_word;rewrite Lu;destruct c;cbn[component_name];rewrite !FLOOKUP_UPDATE;auto. }
exact(conj B(conj D(conj (conj Slot'(conj Image Keep))(conj Tail End)))).
Qed.
End Qz1240.

Module Qz1241.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qz1240 Qz9d Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint array_images {F}(s t:state 64 F)hdr hp cap lanes src cs:Prop:=
match cs with []=>heap_ptr_at t hp |c::rest=>
let count:=component_count cap lanes c in let next:=heap_next hp(n2w(8*count))in
w2n hp+8*count<=w2n next<=w2n heap_limit /\leaf_table_slot t hdr(component_offset c)hp /\
copied_words s t(src c)hp count /\array_images s t hdr next cap lanes src rest end.
Definition outside_updates hdr cs a:=forall c,List.In c cs ->a<>(hdr+n2w(component_offset c):word 64)%w.
Lemma offset_small c:component_offset c+8<=88.
Proof. destruct c;vm_compute;discriminate || reflexivity. Qed.
Lemma offset_distinct c d:component_offset c=component_offset d ->c=d.
Proof. destruct c,d;congruence || discriminate. Qed.
Lemma array_images_transport {F}(s u last t:state 64 F)hdr hp cap lanes src cs:
state_frame t=state_frame last ->
(forall c,List.In c cs ->copied_words s u(src c)(src c)(component_count cap lanes c)) ->
array_images u last hdr hp cap lanes src cs ->array_images s t hdr hp cap lanes src cs.
Proof.

intros Frame;revert hp;induction cs as[|c cs IH];intros hp Src Images;cbn in Images|-*.
- unfold heap_ptr_at;change(FLOOKUP(globals(state_frame t))(strlit "heap_ptr")=Some(ValWord hp));rewrite Frame;exact Images.
- destruct Images as(Fit & Slot & Image & Tail);split;[exact Fit|split].
+ change(leaf_table_slot(state_frame t) hdr (component_offset c) hp);rewrite Frame;exact Slot.
+ split;[intros i I;rewrite (f_equal (fun z=>memory z(hp+n2w(8*i))%w)Frame : memory t(hp+n2w(8*i))%w=memory last(hp+n2w(8*i))%w),Image by exact I;apply(Src c(or_introl eq_refl));exact I|].
apply IH;[intros d D;apply Src;right;exact D|exact Tail].
Qed.
Theorem copy_schedule_images {F}(s t:state 64 F)tab hdr hp cap lanes src cs ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n hdr+88<=w2n hp ->
w2n tab+88<=w2n hdr ->copy_bindings s tab hdr cap lanes ->List.NoDup cs ->
(forall c,List.In c cs ->component_before s tab hdr cap lanes c(src c)) ->
evaluate(copy_schedule cs,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hdr /\array_images s t hdr hp cap lanes src cs /\
forall a,w2n a+8<=w2n hp ->outside_updates hdr cs a ->memory t a=memory s a.
Proof.
revert s t hp;induction cs as[|c cs IH];intros s t hp M H Al L Floor Tab B Dist Sources Run.
- destruct B as(_ & Nn & _);cbn[copy_schedule]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Nn in Run.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;split;[reflexivity|split;[exact H|reflexivity]].
- inversion Dist as[|? ? Fresh NoDup];subst.
pose proof(Sources c(or_introl eq_refl))as(Slot & Asrc & Ext).
destruct(schedule_step s t tab hdr hp cap lanes c cs (src c)ret M H Al L Floor B
(conj Slot(conj Asrc (N.le_trans _ (w2n hdr) (w2n hp) Ext ltac:(lia)))) Run)
as(u & last & Mu & Hu & Au & Fit & Bu & Du & (New & Image & Keep) & Tail & Frame).
set(count:=component_count cap lanes c)in *;set(next:=heap_next hp(n2w(8*count)))in *.
assert(Small:=offset_small c).
assert(Below:forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
{ intros a A;apply Keep;[lia|intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt hp);lia);lia]. }
assert(Src:forall d,List.In d cs ->component_before u tab hdr cap lanes d(src d)).
{ intros d D;destruct(Sources d(or_intror D))as([Dom Cell] & Align & Bound).
split;[split;[rewrite Du;exact Dom|unfold gas_cell;rewrite Below;[exact Cell|pose proof(offset_small d);
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia]]|auto]. }
destruct(IH u last next Mu Hu Au (proj2 Fit) ltac:(lia) Tab Bu NoDup Src Tail)as(R & Images & Old).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(state_frame t)a=memory(state_frame last)a);now rewrite Frame. }
split;[exact R|split].
+ cbn[array_images];fold count next;split;[exact Fit|split].
* destruct New as(D & Written);split.
-- rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-Du;exact D.
-- unfold gas_cell;rewrite Final,Old;[exact Written|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small d).
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia).
apply Fresh;replace c with d by(apply offset_distinct;lia);exact In.
* split.
-- intros i I;rewrite Final,Old;[apply Image;exact I|rewrite frame_slot_offset by(pose proof(w2n_lt next);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small d).
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);lia);lia.
-- eapply array_images_transport;[exact Frame| |exact Images].
intros d In i I;apply Below;destruct(Sources d(or_intror In))as(_ & _ & Bound).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
+ intros a A Apart;rewrite Final,Old;[apply Keep;[exact A|apply Apart;left;reflexivity]|lia|].
intros d In;apply Apart;right;exact In.
Qed.
End Qz1241.

Module Qz1242.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qz123e Qz1240 Qz1241 Qz9d Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition cache_components:=[key_array;node_array;order_array].
Theorem returned_cache_images {F}(s t:state 64 F)tab hp cap lanes src ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->aligned 3 tab ->w2n hp<=w2n heap_limit ->w2n tab+88<=w2n hp ->
has_word s(strlit "t")tab ->leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w(8*lanes)) ->
(forall c,component_before s tab hp cap lanes c(src c)) ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\array_images s t hp (heap_next hp(n2w 88)) cap lanes src cache_components /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(tab+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Al At L Tab T Cap Str Src Run.
destruct(returned_cache_header s t tab hp cap (8*lanes) ret M H L Al At Tab T Cap Str Run)
as(u & last & Mu & Hu & Fit & Tu & Nu & Cu & Su & Old & Image & Tail & Frame).
set(next:=heap_next hp(n2w 88))in *.
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dl.
change(memaddrs(state_frame t)=memaddrs s)in Dt;rewrite Frame in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
assert(Sources:forall c,List.In c cache_components ->component_before u tab hp cap lanes c(src c)).
{ intros c _;destruct(Src c)as([D Cell] & Align & Ext);split;[split;[rewrite Du;exact D|unfold gas_cell;rewrite Old;[exact Cell|pose proof(offset_small c);
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|auto]. }
rewrite cache_array_schedule in Tail.
assert(Dist:List.NoDup cache_components)by(repeat constructor;cbn;intuition discriminate).
destruct(copy_schedule_images u last tab hp next cap lanes src cache_components ret Mu Hu ltac:(apply aligned_align)
(proj2 Fit)(proj1 Fit) Tab (conj Tu(conj Nu(conj Cu Su))) Dist Sources Tail)as(R & Arrays & Same).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(state_frame t)a=memory(state_frame last)a);now rewrite Frame. }
split;[exact R|split].
- eapply array_images_transport;[exact Frame| |exact Arrays].
intros c In i I;apply Old;destruct(Src c)as(_ & _ & Ext);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split.
+ intros i I I4 I5 I6;rewrite Final,Same;[apply Image;exact I|rewrite frame_slot_offset by(pose proof(w2n_lt next);lia);lia|].
intros c In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small c);rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);lia).
destruct c;cbn[component_offset]in Eq;lia.
+ intros a A;rewrite Final,Same;[apply Old;exact A|lia|];intros c In Eq;subst a;pose proof(offset_small c);
rewrite frame_slot_offset in A by(pose proof(w2n_lt next);lia);lia.
Qed.
End Qz1242.

Module Qz1243.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qz1242 Qz1241 Qz1240 Qza0f Qza0c Qzd81 Qza12 Qz1b6 Qz1c0 Qz552.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition row_component row c:=let a:=table_arrays_at row in match c with
|key_array=>array_keys a|node_array=>array_nodes a|order_array=>array_order a end.

Theorem reusable_copy_inputs {F}(s:state 64 F)hp row:
mapped s ->reusable_instance_ready s hp row ->
let tab:=table_address row in let lanes:=table_lanes row in let cap:=array_capacity(table_arrays_at row)in
aligned 3 tab /\w2n tab+88<=w2n hp /\leaf_table_slot s tab 80(n2w cap) /\leaf_table_slot s tab 8(n2w(8*lanes)) /\
forall c,component_before s tab hp cap lanes c(row_component row c).
Proof.
intros M (_ & Width & Wide & Half & Ak & An & Ao & End & pos & next & live & slots & Layout & Header & _) tab lanes cap.
fold cap in End,Layout,Header;unfold insertion_table_layout in Layout.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pos & Sz & [D _] & S & K & Nn & P & O).
assert(At:aligned 3 tab).
{ apply mapped_word_aligned;rewrite <-(proj2 M);change(memaddrs s(tab+n2w 0)%w)in D;rewrite(proj1 WORD_ADD_0)in D;exact D. }
split;[exact At|split;[unfold tab;lia|split;[apply Header;right;right;left;reflexivity|split;[exact S|]]]].
intros c;destruct c;unfold component_before;cbn[row_component component_offset component_count component_lanes];
split;[exact K|split;[exact Ak|]|exact Nn|split;[exact An|]|exact O|split;[exact Ao|]];
unfold table_stride in Kn;unfold lanes,component_count;cbn[component_lanes];nia.
Qed.
Theorem reusable_copy_images {F}(s t:state 64 F)hp row ret:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let cap:=array_capacity(table_arrays_at row)in let lanes:=table_lanes row in
ret=ValWord hp /\array_images s t hp(heap_next hp(n2w 88))cap lanes(row_component row)cache_components /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(table_address row+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ready H Al L T Run cap lanes.
destruct(reusable_copy_inputs s hp row M Ready)as(At & Low & Cap & Str & Src).
exact(returned_cache_images s t (table_address row)hp cap lanes(row_component row)ret M H Al At L Low T Cap Str Src Run).
Qed.
End Qz1243.

Module Qz1244.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import SourceSemantics Parameters.
Import Qz591 Qz572 Qz579 Qz7e0 Qz545 Qz54c Qz58e Qz318 Qz96 Qz9d Qz19a Qz197 Qz195 Qz559 Qz58d.
Open Scope N_scope.
Lemma image_order_slots {F}(s t:state 64 F) old new cap:
copied_words s t old new(cap+1) ->forall i,w2n i<=cap ->memory t(order_slot new i)=memory s(order_slot old i).
Proof. intros Copy i Ix;rewrite !order_slot_offset;apply Copy;lia. Qed.
Lemma image_node_cells {F}(s t:state 64 F) old new cap:
mapped t ->sourceBase<=w2n new ->w2n new+(cap+1)*32<=scratchStart ->aligned 3 new ->
copied_words s t old new((cap+1)*4) ->forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->
memory t(node_field_word new i(n2w off))=memory s(node_field_word old i(n2w off)) /\memaddrs t(node_field_word new i(n2w off)).
Proof.
intros M B E Al Copy i off Ix In;assert(Lane:exists j,off=8*j /\j<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(j & -> & J);rewrite !array_field_address;split;[apply Copy;lia|].
rewrite(proj2 M);apply heap_word_access;assert(Small:scratchStart<dimword 64)by reflexivity;
try(rewrite frame_slot_offset by lia;lia);apply aligned_offset;[exact Al|lia|lia].
Qed.
Theorem image_key_bits {F}(s t:state 64 F) old new cap lanes size:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 new ->
sourceBase<=w2n old ->w2n old+(cap+1)*(8*lanes)<=scratchStart ->
sourceBase<=w2n new ->w2n new+(cap+1)*(8*lanes)<=scratchStart ->size<=8*lanes ->
copied_words s t old new((cap+1)*lanes) ->forall i q,w2n i<=cap ->w2n q<size*8 ->
key_bit t(slot_address new i(8*lanes))q=key_bit s(slot_address old i(8*lanes))q.
Proof.
intros M Mt End Ao An Bo Eo Bn En Width Copy i q Ix Cut.
assert(Cells:forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot new idx)=memory s(order_slot old idx)).
{ intros;rewrite !order_slot_offset;apply Copy;assumption. }
pose proof(relocated_word_bytes s t old new ((cap+1)*lanes) M Mt End Ao An Bo ltac:(nia) Bn ltac:(nia) Cells)as Bytes.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
pose proof(N.mul_le_mono_r _ _ (8*lanes) Ix)as Off.
unfold key_bit;fold j;unfold slot_address.
change(byte_offset new(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset new(w2n i*(8*lanes)))j).
change(byte_offset old(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset old(w2n i*(8*lanes)))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End Qz1244.

Module Qz1245.
Import Base Classical.
Import words.
Import panSem.
Import Qzdb4 Qz198 Qzd95 Qz76f Qz760 Qz195 Qzdad.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->List.In off [0;8;16;24] -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->List.In off [0;8;16;24] ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(cbn;auto));exact Top.
- intros i off L Int Lane;assert(Fit:List.In off [0;8;16;24]) by(destruct Lane;subst;cbn;auto).
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(cbn;auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(cbn;auto)),(Field i 16 L ltac:(cbn;auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(cbn;auto)).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P ltac:(cbn;auto)),(Field _ 16 P ltac:(cbn;auto));auto.
Qed.

Import Qz19a Qzdb0.
Lemma copied_journal_order {F}(s t:state 64 F) nodes moved order fresh pos bits live tag:
indexed_order_entries(memory s)nodes order pos live tag bits ->
(forall j,w2n j<w2n pos ->memory t(order_slot fresh j)=memory s(order_slot order j)) ->
(forall i,live i ->memory t(node_field_word moved i(n2w 16))=memory s(node_field_word nodes i(n2w 16))) ->
indexed_order_entries(memory t)moved fresh pos live tag bits.
Proof.
intros Rows Order Node j J;destruct(Rows j J)as(i & Addr & Live & Tag & Idx).
exists i;split;[rewrite Order by exact J;exact Addr|split;[exact Live|split;[exact Tag|]]].
unfold lookup_word;rewrite Node by exact Live;exact Idx.
Qed.
End Qz1245.

Module Qz1246.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import SourceSemantics Parameters.
Import Qz1243 Qz1244 Qz123e Qz1240 Qz1241 Qz1242 Qza0f Qza0c Qzd81 Qza12 Qz1b6 Qz1c0 Qz552 Qz19f Qz12c Qz9d Qz96 Qz58e Qz318 Qza0d Qz537 Qz592 Qz595 Qz591 Qz19a Qz577 Qz195 Qz197 Qz52e Qz198 Qz559.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma moved_pool_links {F}(s t:state 64 F) old new slots:
pool_links s old slots ->(forall i,List.In i slots ->memory t(node_field_word new i(n2w 0))=memory s(node_field_word old i(n2w 0))) ->
pool_links t new slots.
Proof.
induction slots as[|i rest IH];intros Links Same;[exact I|].
destruct Links as(Head & Tail);split;[unfold node_link;rewrite Same by(now left);exact Head|].
apply IH;[exact Tail|intros;apply Same;now right].
Qed.
Definition copied_cache_row row hp keys nodes order:table_instance:=
{|table_address:=hp;table_bytes:=table_bytes row;table_lanes:=table_lanes row;
table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=array_half(table_arrays_at row)|}|}.
Import Qze24 Qzdbe Qze2a Qz1245 Qzdb0 Qzdb4.
Definition cache_row_shape {F}(strong:bool)(s:state 64 F)row pos next live slots:=
let tab:=table_address row in let a:=table_arrays_at row in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes row in let stride:=table_stride row in let cap:=array_capacity a in
insertion_table_layout s tab(array_keys a)ns ord pos size stride cap /\ node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\root_known_empty s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,
routed_index s tab ns ord root size pos cap live tag(fun i=>slot_address(array_keys a)i stride) /\
(if strong then journal_parent_links(memory s)ns root (n2w size*n2w 8)%w live tag /\
indexed_order_entries(memory s)ns ord pos live tag(n2w size*n2w 8)%w else True))).
Theorem relocated_cache_shape (strong:bool) {F}(s t:state 64 F)hp row ret pos next live slots:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
cache_row_shape strong s row pos next live slots ->
exists keys nodes ord stop,ret=ValWord hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
(sourceBase<=w2n hp /\aligned 3 keys /\aligned 3 nodes /\aligned 3 ord /\w2n ord+(array_capacity(table_arrays_at row)+1)*8<=w2n stop) /\
cache_row_shape strong t (copied_cache_row row hp keys nodes ord) pos next live slots /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run (Layout & Head & Pool & Balance & Nx & Bound & Shape).
destruct(reusable_copy_images s t hp row ret M Ready H Al L T Run)as(R & Images & Header & Older).
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Endian.
pose proof(reusable_copy_inputs s hp row M Ready)as(At0 & Low0 & Cap0 & St0 & _).
destruct Ready as(Base & Width & Wide & Min & Akeys & Anodes & Aorder & End & _).
set(tab:=table_address row)in *;set(a:=table_arrays_at row)in *;set(cap:=array_capacity a)in *;
set(lanes:=table_lanes row)in *;set(size:=table_bytes row)in *.
change(table_stride row)with(8*lanes)in *.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pc & Sz & Len & Str & K & Nn & Count & O).
set(keys:=heap_next hp(n2w 88)).
set(nodes:=heap_next keys(n2w(8*((cap+1)*lanes)))).
set(ord:=heap_next nodes(n2w(8*((cap+1)*4)))).
set(stop:=heap_next ord(n2w(8*((cap+1)*1)))).
change (w2n keys+8*((cap+1)*lanes)<=w2n nodes<=w2n heap_limit /\leaf_table_slot t hp 32 keys /\copied_words s t(array_keys a)keys((cap+1)*lanes) /\
w2n nodes+8*((cap+1)*4)<=w2n ord<=w2n heap_limit /\leaf_table_slot t hp 40 nodes /\copied_words s t(array_nodes a)nodes((cap+1)*4) /\
w2n ord+8*((cap+1)*1)<=w2n stop<=w2n heap_limit /\leaf_table_slot t hp 48 ord /\copied_words s t(array_order a)ord((cap+1)*1) /\heap_ptr_at t stop)in Images.
destruct Images as(Kfit & KP & KC & Nfit & NP & NC & Ofit & OP & OC & Stop).
rewrite N.mul_1_r in OC.
assert(Kstart:w2n hp+88<=w2n keys).
{ destruct(returned_cache_header s t tab hp cap (8*lanes)ret M H L Al At0 Low0 T Cap0 St0 Run)as(_ & _ & _ & _ & Fit & _);exact(proj1 Fit). }
assert(Ak:aligned 3 keys)by apply aligned_align;assert(An:aligned 3 nodes)by apply aligned_align;assert(Ao:aligned 3 ord)by apply aligned_align.
assert(B:sourceBase<=w2n hp)by lia.
assert(Ranges:array_ranges hp nodes ord cap)by(unfold array_ranges;lia).
assert(HeaderCell:forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->forall w,gas_cell s tab(8*i)=Word w ->leaf_table_slot t hp(8*i)w).
{ intros i I I4 I5 I6 w V;split;[rewrite(proj2 Mt);apply heap_word_access;change scratchStart with (w2n heap_limit);
try (rewrite frame_slot_offset by(pose proof(w2n_lt keys);lia);lia);apply aligned_offset;[exact Al|lia|pose proof(w2n_lt keys);lia]|].
unfold gas_cell;rewrite Header by assumption;exact V. }
assert(Node:=image_node_cells s t (array_nodes a)nodes cap Mt ltac:(lia) ltac:(change scratchStart with (w2n heap_limit);lia) An NC).
assert(Order:=image_order_slots s t(array_order a)ord cap OC).
assert(Bits:=image_key_bits s t(array_keys a)keys cap lanes size M Mt Endian Akeys Ak ltac:(lia) ltac:(change scratchStart with (w2n heap_limit);nia)
ltac:(lia) ltac:(change scratchStart with (w2n heap_limit);nia) Sz KC).
assert(Span:w2n ord+(cap+1)*8<=w2n stop)by lia.
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[apply aligned_align|split;[exact(proj2 Ofit)|split;[exact(conj B(conj Ak(conj An(conj Ao Span))))|split;[|exact Older]]]]]].
assert(Slot:forall i v,i<11 ->i<>4 ->i<>5 ->i<>6 ->leaf_table_slot s tab(8*i)v ->leaf_table_slot t hp(8*i)v).
{ intros i v A D E G [_ V];exact(HeaderCell i A D E G v V). }
assert(Len':leaf_table_slot t hp 0(n2w size))by exact(Slot 0 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Len).
assert(S':leaf_table_slot t hp 8(n2w(8*lanes)))by exact(Slot 1 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Str).
assert(C':leaf_table_slot t hp 24 pos)by exact(Slot 3 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Count).
assert(KeySpace:w2n keys+(cap+1)*(8*lanes)<=w2n nodes)by nia.
split;[exact(conj Ranges(conj Kstart(conj KeySpace(conj Pc(conj Sz(conj Len'(conj S'(conj KP(conj NP(conj C' OP))))))))))|].
assert(Head':node_header t hp(pool_head slots)next cap(8*lanes)).
{ intros off v Case;pose proof(Head off v Case)as P;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(Slot 9 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P)|
exact(Slot 8 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P)|
exact(Slot 10 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P)|exact S']. }
split;[exact Head'|split].
- destruct Pool as(Free & ND & All & Links);split;[apply Head';left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(moved_pool_links s t (array_nodes a)nodes slots Links);intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In)).
exact(proj1(Node i 0 ltac:(lia)(or_introl eq_refl))).
- split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Z & Empty & None)|(Pos & root & tag & (Idx & Part & Prefix) & Journal)].
+ left;split;[exact Z|split;[|exact None]];exact(proj2(HeaderCell 7 eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ Empty)).
+ right;split;[exact Pos|exists root,tag];destruct Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
assert(Root':leaf_table_slot t hp 56 root)by exact(Slot 7 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Root).
split.
2:{ destruct strong;[|exact Logic.I];destruct Journal as(Parents & OrderIx);split.
- apply(copied_journal_parents s (memory t)(array_nodes a)nodes root _ live tag Parents (proj1 Tree)(proj1(proj2 Tree))).
intros i off Alive In;pose proof(Bound i Alive);exact(proj1(Node i off ltac:(lia) In)).
- apply(copied_journal_order s t (array_nodes a)nodes(array_order a)ord pos _ live tag OrderIx);
[intros;apply Order;lia|intros i Alive;pose proof(Bound i Alive);exact(proj1(Node i 16 ltac:(lia) ltac:(cbn;auto)))]. }
split.
* split;[exact Ranges|split;[exact Pc|split;[exact Len'|split;[exact C'|split;[exact NP|split;[exact OP|split;[exact Root'|split]]]]]]].
-- apply(rollback_tree_lane_transfer s t (array_nodes a)nodes _ _ _ _ _ Tree);intros i off Alive In;pose proof(Bound i Alive).
destruct(Node i off ltac:(lia) In);auto.
-- intros j J;destruct(Rows j J)as(i & Mem & Alive);exists i;split;[rewrite Order by lia;exact Mem|exact Alive].
* pose proof(proj1 Tree)as Tree0;rewrite word_mul_n2w in Tree0.
apply(transport_key_invariants s t(array_nodes a)nodes(n2w(size*8))live tag Tree0
(fun i=>slot_address(array_keys a)i(8*lanes))(fun i=>slot_address keys i(8*lanes)));
[| |exact Part|exact Prefix].
-- intros i side Alive _;pose proof(Bound i Alive);unfold node_word;destruct side;
[rewrite(proj1(Node i 16 ltac:(lia) ltac:(cbn;auto)))|rewrite(proj1(Node i 8 ltac:(lia) ltac:(cbn;auto)))];reflexivity.
-- intros i q Alive _ Cut;pose proof(Bound i Alive);apply Bits;[lia|rewrite w2n_n2w in Cut;pose proof(N.Div0.mod_le (size*8)(dimword 64));lia].
Qed.

Lemma source_cache_shape {F}(strong:bool)(s:state 64 F)hp row:
reusable_instance_ready s hp row ->(if strong then linked_or_empty s row else True) ->
exists pos next live slots,cache_row_shape strong s row pos next live slots.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct strong.
- intros[Empty|(p & n & ls & tag & free & root & Pos & L & H & P & B & N & V & (Idx & Parents & Rows) & Part & Prefix)].
+ exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(_ & root & tag & Idx & _)];[left;exact E|exfalso].
destruct Idx as(_ & _ & _ & _ & _ & _ & [_ Cell] & (_ & Root & _) & _).
unfold root_known_empty in Empty;rewrite Empty in Cell;injection Cell as <-;specialize(Bound _ Root);change(w2n(n2w 0:word 64))with 0 in Bound;lia.
+ exists p,n,ls,free;split;[exact L|split;[exact H|split;[exact P|split;[exact B|split;[exact N|split;[exact V|]]]]]].
right;split;[exact Pos|exists root,tag;exact(conj(conj Idx(conj Part Prefix))(conj Parents Rows))].
- intros _;exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(P & root & tag & Ix)];[left;exact E|right;split;[exact P|exists root,tag;exact(conj Ix Logic.I)]].
Qed.

Theorem returned_cache_ownership {F}(strong:bool)(s t:state 64 F)hp row ret:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
(if strong then linked_or_empty s row else True) ->
exists keys nodes ord stop,ret=ValWord hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
let copied:=copied_cache_row row hp keys nodes ord in
reusable_instance_ready t stop copied /\(if strong then linked_or_empty t copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run Mode.
destruct(source_cache_shape strong s hp row Ready Mode)as(pos & next & live & slots & Input).
destruct(relocated_cache_shape strong s t hp row ret pos next live slots M Ready H Al L T Run Input)as(keys & nodes & ord & stop & R & Stop & Az & E & (B & Ak & An & Ao & End) & (Lay & Head & Pool & Bal & Nx & Bound & Shape) & Old).
destruct Ready as(_ & Width & Wide & Min & _).
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[exact Az|split;[exact E|split]]]].
- split;[exact B|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[Empty|(Pos & root & tag & Ix & J)];[left;exact Empty|right;split;[exact Pos|exists root,tag;exact Ix]].
- split;[|exact Old];destruct strong;[|exact Logic.I].
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & (Idx & Part & Prefix) & Parents & Rows)];[left;exact Empty|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound(conj(conj Idx(conj Parents Rows))(conj Part Prefix))))))))].
Qed.
End Qz1246.

Module Qz1247.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import extra.
Import Qz1246 Qzd8d Qzd81 Qza12 Qza0f Qza0c Qze32 Qze2a Qz2e9 Qzc4 Qz1029 Qz1d0 Qz102a Qz12c Qz819 Qz123c Qz81e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_cache_copy:prog 64:=match function_body guestFn_compute_state_root with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example copy_decl:FLOOKUP guest_table(strlit "htab_copy")=Some([(strlit "t",One)],(function_body guestFn_htab_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma ready_same_memory {F}(s t:state 64 F)hp row:
reusable_instance_ready s hp row ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->reusable_instance_ready t hp row.
Proof.
intros(Base & Width & Wide & Content) D End Mem;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes row) _ Content (N.le_refl _) Width eq_refl D End).
intros;now rewrite Mem.
Qed.
Local Lemma binding_path {F} k sh f args tail (s caller:state 64 F) target:
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)s target caller ->
exists body ls rt val z,Qz1d0.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let u:=set_var k val(set_locals(locals s)z)in
lreach(DecCall k sh f args tail)s tail u /\lreach tail u target caller.
Proof.
intros Diff Visit;destruct(lreach_first _ _ _ _ Visit)as[(Eq & _)|(q & u & Edge & Tail)];[contradiction|].
inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[exact(lrs _ _ _ _ _ _(lr0 _ _) Edge)|eassumption]]].
Qed.
Theorem reached_cache_ownership (strong:bool) {F}(s caller:state 64 F)hp row bs target:
(if strong then linked_or_empty s row else True) ->mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp row ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72(table_address row) ->
target<>function_body guestFn_compute_state_root ->lreach(function_body guestFn_compute_state_root)s target caller ->
exists u copied stop,table_address copied=hp /\table_bytes copied=table_bytes row /\has_word u(strlit "cache")hp /\
mapped u /\heap_ptr_at u stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\reusable_instance_ready u stop copied /\(if strong then linked_or_empty u copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\lreach(function_body guestFn_compute_state_root)s after_cache_copy u /\lreach after_cache_copy u target caller.
Proof.
intros Link M H Al L Ready Bs [Dom Slot] Inside Visit.
assert(Arg:eval s(gas_load(strlit "bs")72)=Some(ValWord(table_address row))).
{ unfold gas_load;cbn[eval];rewrite(gas_address_eval _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold gas_cell in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(binding_path _ _ _ _ _ s caller target Inside Visit)as(body & ls & rt & val & z & (vs & Args & Lookup & _) & Body & Step & Tail).
change(OPT_MMAP(eval s)[gas_load(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ copy_decl Lookup)as(q & [= <-] & T & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reusable_instance_ready en hp row)by exact(ready_same_memory s en hp row Ready eq_refl eq_refl eq_refl).
assert(Len:if strong then linked_or_empty en row else True).
{ destruct strong;[exact(proj2(truncate_row_data s en hp row eq_refl eq_refl eq_refl(conj Ready Link)))|exact Logic.I]. }
destruct(returned_cache_ownership strong en z hp row val M Ren H Al L T Body Len)
as(keys & nodes & ord & stop & -> & Hz & Az & Limit & Rc & Journal & Old).
set(u:=set_var(strlit "cache")(ValWord hp)(set_locals(locals s)z))in *.
exists u,(copied_cache_row row hp keys nodes ord),stop;split;[reflexivity|split;[reflexivity|split]].
- unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(J:if strong then linked_or_empty u(copied_cache_row row hp keys nodes ord) else True).
{ destruct strong;[exact(proj2(truncate_row_data z u stop _ eq_refl eq_refl eq_refl(conj Rc Journal)))|exact Logic.I]. }
exact(conj(mapped_preserved _ _ _ _ Body M)(conj Hz(conj Az(conj Limit(conj
(ready_same_memory z u stop _ Rc eq_refl eq_refl eq_refl)(conj J(conj Old(conj Step Tail)))))))).
Qed.


Import Qz1038.
Lemma replay_cache_local {F}(u s:state 64 F)hp q:
has_word u(strlit "cache")hp ->lreach after_cache_copy u q s ->has_word s(strlit "cache")hp.
Proof.
intros Addr Site;unfold has_word;rewrite(lreach_lkeep (strlit "cache")after_cache_copy u q s ltac:(vm_compute;reflexivity) Site);exact Addr.
Qed.

Lemma earlier_region_separated_from_cache {F}(s:state 64 F)hp row base bytes word:
reusable_instance_ready s hp row ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(table_address row) ->
contained_word base bytes word ->separated_row_word hp row word.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _) Low Size Early Word.
exists base,bytes;split;[exact Low|split;[exact Size|split;[lia|split;[|exact Word]]]].
unfold table_outside_segment,segment_apart;repeat split;left;lia.
Qed.
End Qz1247.

Module Qz1248.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz785 Qz489 Qz5cd Qz343 Qz1d0 Qz1dd Qz30f Qz487 Qza1 Qzf Qz1029 Qzbf Qz483 Qz488.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition neutral_statement(p:prog 64):bool:=
match p with
| Skip | Assign Local _ _ | panLang.Return _ | Raise _ _=>true
| _=>false
end.

Definition preserves_lexical_invocation {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop) site f args:=
forall s body ls rt r t,lreach root start site s ->P s ->
Qz1d0.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->P t.

Lemma lexical_invocation_from_reached {F} root(start:state 64 F) P site f args:
preserves_invocation root start P site f args ->
preserves_lexical_invocation root start P site f args.
Proof.
intros Frame s body ls rt r t At.
exact(Frame s body ls rt r t(lreach_reached _ _ _ _ At)).
Qed.

Section LexicalInvariant.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis code_start:code start=guest_table.
Variable callee:funname->bool.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->
preserves_lexical_invocation root start P p f args.

Local Definition preserves_lexical_phrase p:=
forall s r t,lreach root start p s ->P s ->evaluate(p,s)=(r,t) ->launch_flow r ->P t.

Local Lemma neutral_statement_sound p:
neutral_statement p=true ->preserves_lexical_phrase p.
Proof.
intros Check s r t At Own Run _.
assert(Read:read_only(fun _=>false)p=true).
{ destruct p;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qza1.read_only Qza0.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false)).
{ unfold read_env;intros f Impossible;discriminate Impossible. }
exact(same s t(read_only_sound _ NoCalls p Read s t r (lreach_code _ _ _ _ code_start At) Run)Own).
Qed.

Local Lemma preserves_lexical_while g p:
ordinary_with_bytes p=true ->preserves_lexical_phrase p ->preserves_lexical_phrase(While g p).
Proof.
intros Safe Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection Run as <- <-;contradiction].
destruct(negb _)eqn:On;[|injection Run as <- <-;exact Own].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(lrs _ _ _ _ _ _ At(l_wbody g p s w G Nz Tick))as Inside.
pose proof(same s (dec_clock s) eq_refl Own)as Entry.
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(byte_flow_sound p Safe _ _ _ B)as Ord;destruct v;try contradiction;
injection Run as <- <-;exact(Body _ _ _ Inside Entry B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in *;lia).
exact(IH(clock u)L u eq_refl r t(lrs _ _ _ _ _ _ At(l_wnext g p s w None u G Nz Tick B(or_introl eq_refl)))
(Body _ _ _ Inside Entry B Logic.I)Run Flow).
Qed.

Local Lemma preserves_lexical_bound key sh f args p:
preserves_lexical_invocation root start P(DecCall key sh f args p)f args ->
preserves_lexical_phrase p ->preserves_lexical_phrase(DecCall key sh f args p).
Proof.
intros Call Tail s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shape in Run;[|injection Run as <- <-;contradiction].
apply andb_true_iff in Shape as(A & C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[o v]eqn:Post in Run;injection Run as <- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont key sh f args p s body ls rt value u Enter B A C))as AtNext.
apply(same v);[reflexivity|].
exact(Tail next o v AtNext (same u next eq_refl(Call _ _ _ _ _ _ At Own Enter B Logic.I))Post Flow).
- injection Run as <- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.

Local Lemma preserves_lexical_plain dst f args:
local_destination dst=true ->
preserves_lexical_invocation root start P(panLang.Call(Some(dst,None))f args)f args ->
preserves_lexical_phrase(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Call s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
pose proof(Call _ _ _ _ _ _ At Own Enter B Logic.I)as Frame.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in Run;
injection Run as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Frame) end.
- injection Run as <- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.

Local Lemma lexical_check_sound p:
invariant_check neutral_statement callee p=true ->preserves_lexical_phrase p.
Proof.
induction p.
all:cbn[invariant_check neutral_statement].
all:try lazymatch goal with |- false=true -> _=>intro Check;discriminate Check end.
all:try lazymatch goal with |- true=true -> preserves_lexical_phrase ?leaf =>
intro Check;exact(neutral_statement_sound leaf Check) end.
all:try lazymatch goal with |- context[match ?place with Local=>_ | Global=>_ end] =>
destruct place;intro Check;[apply neutral_statement_sound;reflexivity|discriminate Check] end.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply preserves_lexical_while;[exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|] end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply preserves_lexical_plain;[exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply preserves_lexical_bound;[apply calls;[exact K|split;reflexivity]|auto].
Qed.

Theorem reflected_lexical_invariant q t:
invariant_check neutral_statement callee root=true ->
P start ->lreach root start q t ->P t.
Proof.
intros Check Init At.
assert(Both:invariant_check neutral_statement callee q=true /\P t).
{ induction At as[|p s q t At(Q & Own)Edge];[auto|].
destruct Edge;cbn[invariant_check neutral_statement]in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s (set_var x val s) eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(lexical_check_sound p A s None u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s (dec_clock s) eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[invariant_check neutral_statement];now rewrite Ord,B|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(lexical_check_sound p B (dec_clock s) None u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s (dec_clock s) eq_refl Own)H2 Logic.I).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u (set_var key val(set_locals(locals s)u)) eq_refl).
exact(calls(DecCall key sh f args q)f args Ready(conj eq_refl eq_refl)
s body ls rt (Some(panSem.Return val))u At Own H H0 Logic.I). }
exact(proj2 Both).
Qed.
End LexicalInvariant.
End Qz1248.

Module Qz1249.
Import Base Classical.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz248 Qz1029 Qz1038 Qz1d0 Qz1dd Qz30f Qzf Qzd.

Local Definition state_replay_body:=function_body guestFn_compute_state_root.
Local Definition no_mark(_:prog 64):=false.
Local Definition outside_replay :=
fun f=>negb(existsb(fun g=>bool_decide(f=g))(map strlit
["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).
Local Definition no_constructor_call(p:prog 64):bool:=
match allcalls(strlit "mpt_from_witness")p with []=>true|_=>false end.
Local Definition replay_callee_check(d:funname*(list(varname*shape)*(prog 64*shape))) :=
negb(outside_replay(fst d)) || no_constructor_call(fst(snd(snd d))).

Local Example replay_call_closure:
forallb(excluded_entry no_mark outside_replay)(functions guestAst)=true /\
excludes_site no_mark outside_replay state_replay_body=true /\
forallb replay_callee_check(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst.

Local Lemma replay_lookup_allows_no_constructor f ps p sh:
FLOOKUP guest_table f=Some(ps,(p,sh)) ->
outside_replay f=true ->allcalls(strlit "mpt_from_witness")p=[].
Proof.
intros Lookup Allowed.
unfold guest_table in Lookup;rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)(proj2(proj2 replay_call_closure))_ Find)as Pass.
unfold replay_callee_check in Pass;cbn[fst snd]in Pass;rewrite Allowed in Pass.
unfold no_constructor_call in Pass.
destruct(allcalls(strlit "mpt_from_witness")p)eqn:Calls;[reflexivity|discriminate Pass].
Qed.

Local Opaque evaluate guest_table.

Theorem replay_constructor_in_local_activation {F}(en site:state 64 F) q args:
code en=guest_table ->
reached state_replay_body en q site ->
calls_here q(strlit "mpt_from_witness")args ->
lreach state_replay_body en q site.
Proof.
intros Code Visit Here.
destruct(activation_split _ _ _ _ Visit)
as[Local|(p & s & f & actual & b & ls & sh & Route & Call & Enter & Path)];[exact Local|].
destruct replay_call_closure as(Closed & Base & _).
assert(Safe:forall p u,reached state_replay_body en p u ->excludes_site no_mark outside_replay p=true).
{ intros cmd u Trace;induction Trace;[exact Base|].
exact(exclusion_step _ _ Closed _ _ _ _ (path_code _ _ Code _ _ Trace) H IHTrace). }
pose proof(Safe _ _ Route)as Pass.
assert(Allowed:outside_replay f=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[<- _];
try destruct o as[[dst [[tag [key handler]]|]]|];
cbn[excludes_site no_mark negb]in Pass;repeat rewrite andb_true_iff in Pass;tauto. }
destruct Enter as(vs & _ & Lookup & _).
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Route)in Lookup.
destruct(FLOOKUP guest_table f)as[[ps [body ret]]|]eqn:Found;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as Mentioned.
rewrite(replay_lookup_allows_no_constructor f ps body ret Found Allowed)in Mentioned.
contradiction.
Qed.
End Qz1249.

Module Qz124a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1248 Qz785 Qz489 Qz1249 Qz1029 Qz30f Qz1d0 Qz1dd Qza1 Qzf Qzb Qzd Qz432.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_call_family(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_copy";"htab_new";"htab_item";"htab_has";"htab_set";"ws_storage_root_of";
"mpt_from_witness";"alloc";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";
"memcpy";"mpt_set";"mpt_root";"ws_get_account_optional";"htab_get";
"encode_account";"cache_get_root"]).

Example replay_invariant_checked:
invariant_check neutral_statement replay_call_family replay_body=true.
Proof. vm_compute;reflexivity. Qed.

Definition replay_registry_interval {F}(en:state 64 F)(ws:word 64)(hi:N)(s:state 64 F):Prop:=
allocated_through(w2n ws)(globals s) /\
forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory en a.

Lemma replay_registry_interval_frame {F}(en s t:state 64 F) ws hi:
memory_globals t=memory_globals s ->
replay_registry_interval en ws hi s ->replay_registry_interval en ws hi t.
Proof.
intros Frame Own;unfold replay_registry_interval.
rewrite(f_equal fst Frame:memory t=memory s),(f_equal snd Frame:globals t=globals s).
exact Own.
Qed.

Definition replay_registry_call_frames {F}(en:state 64 F) ws hi:Prop:=
forall p f args,replay_call_family f=true ->calls_here p f args ->
preserves_lexical_invocation replay_body en (replay_registry_interval en ws hi) p f args.

Theorem replay_registry_at_constructor {F}(en site:state 64 F) ws hi q args:
code en=guest_table ->allocated_through(w2n ws)(globals en) ->
replay_registry_call_frames en ws hi ->
reached replay_body en q site ->calls_here q(strlit "mpt_from_witness")args ->
replay_registry_interval en ws hi site.
Proof.
intros Code Alloc Calls At Here.
pose proof(replay_constructor_in_local_activation en site q args Code At Here)as Local.
refine(reflected_lexical_invariant replay_body en (replay_registry_interval en ws hi)
(fun s t Frame Own=>replay_registry_interval_frame en s t ws hi Frame Own) Code replay_call_family Calls q site _ _ Local).
- exact replay_invariant_checked.
- exact(conj Alloc(fun _ _ _=>eq_refl)).
Qed.
End Qz124a.

Module Qz124b.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz123a Qz2e9 Qz2c1 Qza0 Qz1d1 Qz1d0 Qz1dd Qzf Qzd Qzb Qz1e Qz11 Qz1a0 Qz9b Qzb0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_copied_allocation {F}(s t:state 64 F) key de se tail hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
evaluate(DecCall key One(strlit "alloc")[de]
(Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
exists n u last,eval s de=Some(ValWord n) /\
mapped u /\heap_ptr_at u(heap_next hp n) /\w2n hp+w2n n<=w2n(heap_next hp n) /\
w2n(heap_next hp n)<=w2n heap_limit /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))) /\
locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Map Heap Limit Size Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(heap_alloc_return (set_locals ls(dec_clock s)) allocated n value (proj1 Map) Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(returning_sequence (discard "memcpy"[Var Local key;se;de]) tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(returning_copy_keeps_older_words before u _ _ _ hp n Mb Destination Length ltac:(lia) Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))))by exact(eq_trans Frame Globals).
exists n,u,done_;split;[exact Nval|split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split]].
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[exact Space|split;[exact Top|split;[exact Gu|]]].
split.
+ rewrite(discard_call_locals _ _ _ _ Copy);reflexivity.
+ split;[|exact(conj TailRun eq_refl)].
intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
Qed.
End Qz124b.

Module Qz124c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz124b Qzb Qzd Qzf Qz1dd Qz1d0 Qza0 Qz1e Qz2c1 Qz99 Qzc0 Qz96 Qz9d Qz1a0 Qz9b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition copied_record_store off key:prog 64:=
Store(Op asm.Add[Var Local(strlit "n");Const(n2w off)])(Var Local(strlit key)).

Local Lemma copied_record_store_frame {F}(s t:state 64 F) base off key:
mapped s ->has_word s(strlit "n")base ->w2n base+off<dimword 64 ->
evaluate(copied_record_store off key,s)=(None,t) ->
mapped t /\globals t=globals s /\locals t=locals s /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Map N Fit Run.
split;[exact(mapped_preserved _ _ _ _ Run Map)|].
destruct(store_keeps_bindings _ _ _ _ Run)as(Local & Global).
split;[exact Global|split;[exact Local|]].
intros a Older.
eapply(store_above s t _ _ (base+n2w off)%w (w2n base) Map);[| |exact Run|lia].
- cbn[eval OPT_MMAP];rewrite N.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite frame_slot_offset by exact Fit;lia.
Qed.

Local Definition copy_region_size stride:exp 64:=
Panop Mul[Op asm.Add[Var Local(strlit "nodecap");Const(n2w 1)];stride].

Local Ltac copy_length_same :=
intros z value;cbn[copy_region_size eval OPT_MMAP set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE;reflexivity.

Theorem returning_table_copy_older_words {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
exists next,ret=ValWord hp /\heap_ptr_at t next /\w2n hp+88<=w2n next<=w2n heap_limit /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Heap Limit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cap & finished1 & _ & Body1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body1)as(stride & finished2 & _ & Body2 & ->).
set(en:=set_var(strlit "stride")stride(set_var(strlit "nodecap")cap s))in *.
destruct(returning_copied_allocation en finished2 (strlit "n")(Const(n2w 88)) _ _ hp ret Map Heap Limit
ltac:(copy_length_same)Body2)as(n0 & header & last0 & N0 & Mh & Hh & G0 & C0 & Gh & Lh & Wh & Rest0 & Exit0).
change(Some(ValWord(n2w 88:word 64))=Some(ValWord n0))in N0;injection N0 as <-.
set(hp1:=heap_next hp(n2w 88))in *.
change(w2n(n2w 88:word 64))with 88 in G0.
assert(Header:has_word header(strlit "n")hp)by(unfold has_word;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct(returning_copied_allocation header last0 (strlit "keys")(copy_region_size(Var Local(strlit "stride"))) _ _ hp1 ret Mh Hh C0
ltac:(copy_length_same)Rest0)as(n1 & keys & last1 & _ & Mk & Hk & G1 & C1 & Gk & Lk & Wk & Rest1 & Exit1).
set(hp2:=heap_next hp1 n1)in *.
assert(HkN:has_word keys(strlit "n")hp)by(unfold has_word;rewrite Lk,FLOOKUP_UPDATE;exact Header).
destruct(returning_sequence (copied_record_store 32 "keys") _ keys last1 ret eq_refl Rest1)
as(keys_written & PutK & Follow1).
destruct(copied_record_store_frame keys keys_written hp 32 "keys" Mk HkN ltac:(pose proof(w2n_lt hp1);lia) PutK)
as(Mk' & Gk' & Lk' & Wk').
assert(Hk':heap_ptr_at keys_written hp2)by(unfold heap_ptr_at;now rewrite Gk').
destruct(returning_copied_allocation keys_written last1 (strlit "nodes")(copy_region_size(Const(n2w 32))) _ _ hp2 ret Mk' Hk' C1
ltac:(copy_length_same)Follow1)as(n2 & nodes & last2 & _ & Mn & Hn & G2 & C2 & Gn & Ln & Wn & Rest2 & Exit2).
set(hp3:=heap_next hp2 n2)in *.
assert(HnN:has_word nodes(strlit "n")hp)by(unfold has_word;rewrite Ln,FLOOKUP_UPDATE,Lk';exact HkN).
destruct(returning_sequence (copied_record_store 40 "nodes") _ nodes last2 ret eq_refl Rest2)
as(nodes_written & PutN & Follow2).
destruct(copied_record_store_frame nodes nodes_written hp 40 "nodes" Mn HnN ltac:(pose proof(w2n_lt hp1);lia) PutN)
as(Mn' & Gn' & Ln' & Wn').
assert(Hn':heap_ptr_at nodes_written hp3)by(unfold heap_ptr_at;now rewrite Gn').
destruct(returning_copied_allocation nodes_written last2 (strlit "order")(copy_region_size(Const(n2w 8))) _ _ hp3 ret Mn' Hn' C2
ltac:(copy_length_same)Follow2)as(n3 & order & last3 & _ & Mo & Ho & G3 & C3 & Go & Lo & Wo & Rest3 & Exit3).
set(hp4:=heap_next hp3 n3)in *.
assert(HoN:has_word order(strlit "n")hp)by(unfold has_word;rewrite Lo,FLOOKUP_UPDATE,Ln';exact HnN).
destruct(returning_sequence (copied_record_store 48 "order") _ order last3 ret eq_refl Rest3)
as(order_written & PutO & Finish).
destruct(copied_record_store_frame order order_written hp 48 "order" Mo HoN ltac:(pose proof(w2n_lt hp1);lia) PutO)
as(Mo' & Go' & Lo' & Wo').
assert(LastN:has_word order_written(strlit "n")hp)by(unfold has_word;rewrite Lo';exact HoN).
change(evaluate(panLang.Return(Var Local(strlit "n")),order_written)=(Some(panSem.Return ret),last3))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body eval]in Finish;rewrite LastN in Finish.
assert(Last:ret=ValWord hp /\state_frame last3=state_frame order_written).
{ destruct(_<=?_)in Finish;[|discriminate Finish].
injection Finish as <- <-;split;reflexivity. }
destruct Last as(Returned & Exit4).
assert(Frame:state_frame last0=state_frame last3).
{ rewrite Exit1,Exit2,Exit3;reflexivity. }
exists hp4;split;[exact Returned|split].
- unfold heap_ptr_at;change(FLOOKUP(globals(state_frame finished2))(strlit "heap_ptr")=Some(ValWord hp4)).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)(strlit "heap_ptr")=Some(ValWord hp4)).
now rewrite Go'.
- split;[lia|split].
+ intros key Other.
change(FLOOKUP(globals(state_frame finished2))key=FLOOKUP(globals s)key).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)key=FLOOKUP(globals s)key).
rewrite Go',Go,FLOOKUP_UPDATE,Gn',Gn,FLOOKUP_UPDATE,Gk',Gk,FLOOKUP_UPDATE,Gh,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[Same|Apart];[congruence|reflexivity].
+ intros a Older.
change(memory(state_frame finished2)a=memory s a);rewrite Exit0,Frame,Exit4.
change(memory order_written a=memory s a).
rewrite Wo',Wo,Wn',Wn,Wk',Wk,Wh by lia;reflexivity.
Qed.
End Qz124c.

Module Qz124d.
Import Base.
Import Ast.
Import Qzd.
Definition lookup_scope(local:bool):=if local then function_body guestFn_ws_get_account_optional else function_body guestFn_compute_state_root.
End Qz124d.

Module Qz124e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz124a Qz489 Qz844 Qz124c Qz432 Qz5ca Qzed Qz2e9 Qz959 Qz483 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz2ef Qz9b Qzb0 Qz1a0 Qz99.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_allocators(f:funname):bool:=
bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") ||
bool_decide(f=strlit "htab_copy").

Lemma replay_allocator_names f:
replay_allocators f=true ->
f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "htab_copy".
Proof.
unfold replay_allocators;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec;tauto.
Qed.

Lemma replay_allocator_quiet f:
replay_allocators f=true ->evm_quiet_fn f=true.
Proof.
intros IsAllocator;destruct(replay_allocator_names f IsAllocator)as[H|[H|H]];
subst f;vm_compute;reflexivity.
Qed.

Lemma returning_replay_allocation {F}(s t:state 64 F) f vs pc ls sh hp ret:
replay_allocators f=true ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Name M Heap Limit Lookup Run.
destruct(replay_allocator_names f Name)as[Alloc|[New|Copy]];subst f.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(bytes & _ & Input & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t bytes ret (proj1 M) Input Run)
as(old & Old & Grow & Max & _ & Mem & G).
change(heap_ptr_at s old)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
split.
+ exists(heap_next hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Grow Limit);lia].
+ intros a _;exact(f_equal(fun m=>m a)Mem).
- assert(Decl:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) t (function_body guestFn_htab_new) _ (w2n hp)).
* vm_compute;reflexivity.
* exact M.
* exists hp;exact(conj Heap(conj(N.le_refl _)Limit)).
* exact Run.
* right;exists ret;reflexivity.
+ exact(constructor_heap_prefix (set_locals ls(dec_clock s)) t hp ret M Heap Limit Run).
- assert(Decl:FLOOKUP guest_table(strlit "htab_copy")=
Some([(strlit "t",One)],(function_body guestFn_htab_copy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_table_copy_older_words (set_locals ls(dec_clock s)) t hp ret M Heap Limit Run)
as(next & _ & Next &(Room & Max) & _ & Words).
split;[exists next;split;[exact Next|lia]|exact Words].
Qed.

Import Qz124d.
Theorem scoped_replay_allocator_keeps_registry {F}(local:bool)(en:state 64 F) ws hi q f args:
mapped en ->replay_allocators f=true ->
preserves_invocation (lookup_scope local) en (replay_registry_interval en ws hi) q f args.
Proof.
intros Map Name s pc ls sh r t At ((hp & Heap & Fit & Limit) & Words) Entry Run Flow.
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct r as[[| | | |ret|tag value|evt]|];cbn[finish_or_error]in Flow;try contradiction.
- destruct Entry as(vs & _ & Lookup & _);rewrite(proj1 M)in Lookup.
destruct(returning_replay_allocation s t f vs pc ls sh hp ret Name M Heap Limit Lookup Run)
as((next & Next & Grow & Max) & Keep).
split;[exists next;split;[exact Next|lia]|].
intros a Low High;rewrite Keep by lia;exact(Words a Low High).
- subst tag.
pose proof(quiet_callee s f args pc ls sh (proj1 M)Entry (replay_allocator_quiet f Name))as Quiet.
exact(False_rect _(evm_free_sound (pc,set_locals ls(dec_clock s)) (proj1 M)Quiet _ _ Run value eq_refl)).
Qed.

Theorem replay_allocator_keeps_registry {F}(en:state 64 F) ws hi q f args:
mapped en ->replay_allocators f=true ->
preserves_invocation replay_body en (replay_registry_interval en ws hi) q f args.
Proof. exact(scoped_replay_allocator_keeps_registry false en ws hi q f args). Qed.
End Qz124e.

Module Qz124f.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz124a Qz489 Qz192 Qz1e6 Qza0 Qza1 Qzd Qzf Qz1d0 Qz1dd.

Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_readers(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_item";"htab_has";"htab_get";"u256_is_zero"]).

Local Definition lookup_reads(f:funname):bool:=
bool_decide(f=strlit "htab_find_leaf") || bool_decide(f=strlit "memeq").

Local Lemma lookup_reads_sound {F}:@observed_env F _ (fun s=>s) lookup_reads.
Proof.
intros f IsLookup;apply orb_true_iff in IsLookup as[Leaf|Equal];apply bool_decide_spec in Leaf || apply bool_decide_spec in Equal.
- subst f;eapply(observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_find_leaf One);
[vm_compute;reflexivity|exact leaf_preserves_frame].
- subst f;eapply(observed_guest_body _ [(strlit "a",One);(strlit "b",One);(strlit "n",One)] guestFn_memeq One);
[vm_compute;reflexivity|exact comparison_preserves_frame].
Qed.

Local Lemma replay_readers_sound {F}:@observed_env F _ (fun s=>s) replay_readers.
Proof.
intros f Check;unfold replay_readers in Check;cbn[List.map List.existsb]in Check.
repeat rewrite orb_true_iff in Check.
destruct Check as[Item|[Has|[Get|[Zero|Impossible]]]];try discriminate Impossible.
all:match goal with H:bool_decide(?actual=_)=true|-_=>apply bool_decide_spec in H;subst actual end.
- eapply(observed_guest_body _ [(strlit "t",One);(strlit "ordinal",One)] guestFn_htab_item (Comb[One;One;One]));
[vm_compute;reflexivity|apply pure_frame;vm_compute;reflexivity].
- eapply(observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_has One);
[vm_compute;reflexivity|].
exact(@read_only_observation F _ (fun s=>s) lookup_reads lookup_reads_sound
(function_body guestFn_htab_has) ltac:(vm_compute;reflexivity)).
- eapply(observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_get (Comb[One;One]));
[vm_compute;reflexivity|].
exact(@read_only_observation F _ (fun s=>s) lookup_reads lookup_reads_sound
(function_body guestFn_htab_get) ltac:(vm_compute;reflexivity)).
- eapply(observed_guest_body _ [(strlit "a",Comb[One;One;One;One])] guestFn_u256_is_zero One);
[vm_compute;reflexivity|apply pure_frame;vm_compute;reflexivity].
Qed.

Theorem replay_reader_memory_globals {F}(s t:state 64 F) f vs body ls rt r:
code s=guest_table ->replay_readers f=true ->
lookup_code (code s) f vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Code Reader Lookup Run;rewrite Code in Lookup.
exact(f_equal (@memory_globals F)
(replay_readers_sound f Reader vs body ls rt Lookup (set_locals ls(dec_clock s)) t r Code Run)).
Qed.

Theorem replay_reader_keeps_registry {F}(en:state 64 F) ws hi q f args:
code en=guest_table ->replay_readers f=true ->
preserves_invocation replay_body en (replay_registry_interval en ws hi) q f args.
Proof.
intros Code Reader s pc ls sh r t At Own (vs & Args & Lookup & Time) Run _.
pose proof(path_code _ _ Code _ _ At)as C;rewrite C in Lookup.
pose proof(replay_readers_sound f Reader vs pc ls sh Lookup (set_locals ls(dec_clock s)) t r C Run)as Eq.
apply(replay_registry_interval_frame en s t ws hi);[exact(f_equal (@memory_globals F)Eq)|exact Own].
Qed.
End Qz124f.

Module Qz1250.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qz123d Qz1247 Qz124e Qz124f Qze32 Qze6a Qza12 Qzd81 Qz432 Qzdff Qz1d0 Qz123c Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table.




Lemma replay_cache_segment_frame {F}(s t:state 64 F)hp row stop:
truncate_row s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments row b n ->contained_word b n a ->memory t a=memory s a) ->truncate_row t stop row.
Proof. intros R H D B Fm;exact(cache_heap_advance t hp stop row(truncate_row_segments s t hp row R D B Fm)H). Qed.
Lemma replay_older_cache_frame {F}(s t:state 64 F)hp row stop:
truncate_row s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->truncate_row t stop row.
Proof.
intros R Grow D Byte Same;apply(replay_cache_segment_frame s t hp row stop R Grow D Byte).
intros b n a Seg Cell;destruct(proj1 R)as(Base & Width & Wide & Content).
destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b n Seg)as(_ & _ & Top).
apply Same;unfold contained_word in Cell;lia.
Qed.
End Qz1250.

Module Qz1251.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Qz19a Qz801 Qz1c0 Qzd81 Qza12 Qza0c Qza0f Qza0d Qz96 Qz9d Qz537.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem earlier_item_key {F}(en t:state 64 F)fence row ordinal key value:
reusable_instance_ready en fence row ->has_word en(strlit "t")(table_address row) ->has_word en(strlit "ordinal")ordinal ->
evaluate(function_body guestFn_htab_item,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;value])),t) ->
w2n key+table_bytes row+7<=w2n fence.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bounds & Shape) T O Run.
destruct Lay as((_ & NR & _) & _ & KN & Pc & Size & _ & Str & K & _ & Count & Ord).
destruct(item_return_cases _ _ _ _ _ _ T O Count Run)as[Bad|(Ix & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(Pos & root & tag & (_ & _ & _ & _ & _ & _ & _ & _ & Rows) & _)];[change(w2n ordinal<0)in Ix;lia|].
destruct(Rows ordinal Ix)as(leaf & Read & Alive);pose proof(Bounds leaf Alive)as Bound.
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T O K Str Ord Read Tail)as(v & Eq);injection Eq as -> _.
rewrite <-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,frame_slot_offset.
- pose proof(N.mul_le_mono_r _ _ (table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _ (proj2 Bound)(proj2 Nx))));nia.
- pose proof(w2n_lt fence);pose proof(N.mul_le_mono_r _ _ (table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _ (proj2 Bound)(proj2 Nx))));nia.
Qed.
End Qz1251.

Module Qz1252.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma store_step {F} de ve(s t:state 64 F) r:evaluate(panLang.Store de ve,s)=(r,t) ->
(r=Some Error /\t=s) \/(r=None /\exists dst v m,eval s de=Some(ValWord dst) /\eval s ve=Some v /\
mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[[[dst]| |]|]eqn:D;try(left;injection E as <- <-;split;reflexivity).
destruct(eval s ve)as[v|]eqn:V;[|left;injection E as <- <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|left;injection E as <- <-;split;reflexivity].
right;injection E as <- <-;split;[reflexivity|exists dst,v,m;auto].
Qed.
(* A word store to ev+k, 48<=k<=224, keeps protected frame cells; it ends normally or with Error. *)
Lemma ev_store {F} k ve(s t:state 64 F) r(ev a:word 64):evaluate(panLang.Store(gas_addr(strlit "ev")k)ve,s)=(r,t) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->48<=k ->k+8<=232 ->
frame_record ev ->hcell ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(gas_address_eval s _ ev k Ev)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
destruct(hcell_offsets ev a Ha)as(j & -> & J).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
apply(misses_words_sound _ _ _ _ _ _(hwords_miss ev j k(flatten(ValWord w))Fr J ltac:(right;left;rewrite(eq_refl:flatten(ValWord w)=[panSem.Word w]);cbn[length];change(N.of_nat 1)with 1;lia))M).
Qed.
Lemma acall_none {F} x f args(s w:state 64 F):evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(None,w) ->
exists b ls rt v z,entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
w=set_var x v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
exists b,ls,rt,v,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Lemma seq_some {F} p q(s t:state 64 F) res:evaluate(Seq p q,s)=(Some res,t) ->
evaluate(p,s)=(Some res,t) \/exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(Some res,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[left;injection E as -> ->;reflexivity|right;exists m;auto].
Qed.
Lemma return_mem {F} ex(s t:state 64 F) r:evaluate(panLang.Return ex,s)=(r,t) ->memory t=memory s /\r<>None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat(match type of E with context[match ?x with _=>_ end]=>destruct x end);
injection E as <- <-;split;try reflexivity;discriminate.
Qed.
Lemma vw_local {F}(x:state 64 F) k w:FLOOKUP(locals x)k=Some(ValWord w) ->forall v,eval x(Var Local k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma vw_global {F}(x:state 64 F) k w:FLOOKUP(globals x)k=Some(ValWord w) ->forall v,eval x(Var Global k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma vw_const {F}(x:state 64 F) c:forall v,eval x(Const c)=Some v ->exists w',v=ValWord w'.
Proof. intros v V;cbn[eval]in V;injection V as <-;eexists;reflexivity. Qed.
(* set_retdata keeps every protected frame cell: its stores hit ev+144/152/216 only, and its memcpy targets either the
   current return-data buffer [ev+144,+[ev+216]) (premise: below rec) or a fresh alloc(n+8) block (heap_ptr<=scratchStart<=rec). *)
Theorem set_retdata_hkeep {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->
gas_cell s ev 144=panSem.Word rd ->gas_cell s ev 216=panSem.Word cp ->w2n rd+w2n cp<=w2n rec ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Ha.
pose proof(hcell_above ev rec a Fr B Ha)as Up;pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- (* n=0: three stores and return *)
apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(ifskip_none _ _ _ _ E1)as(g1 & _ & [(_ & Ex)|(_ & ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl). }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv & u1 & Ecv & E3 & ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv & u2 & Edv & E4 & ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !setv_other by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(setv_here _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=guest_table /\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1 & Eac & Est).
destruct(acall_none _ _ _ _ _ Eac)as(ba & lsa & rta & va & za & Ena & Eba & ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(alloc_dest x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp & -> & Bd).
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za(nv+n2w 8)%w(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza) end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite setv_other by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2 & Es1 & Es2).
destruct(ev_store 144 _ _ _ _ _ a Es1 Evm(vw_local _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & L2 & G2' & C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store 216 _ _ _ _ _ a Es2 Evm2(vw_local _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & L3 & G3 & C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in *;lia].
- pose proof(cmp_false asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw & Cw & Evw & Lnw & d & Ldw & Bdw).
eapply returning_sequence in E6;[|vm_compute;reflexivity];destruct E6 as(w2 & Em & E7).
destruct(call_none _ _ _ _ Em)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Av:memcpy_avoids w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as <-;injection A3 as <-.
rewrite Dw in *;split;[lia|split;[lia|right;lia]]. }
pose proof(mc_keep w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cw in Lkm.
rewrite(preserves_key_sound(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(seq_some _ _ _ _ _ E7)as[Es|(m4 & Es & Er)];
[destruct(ev_store 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M4 & _).
destruct(return_mem _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
(* set_retdata(_,0): only the three ev-slot stores run. *)
Theorem set_retdata_zero_hkeep {F}(s t:state 64 F)(ev ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(ifskip_none _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z & _)]).
+ destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl).
+ cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as <-;vm_compute in Z;discriminate Z.
Qed.
End Qz1252.

Module Qz1253.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* keccak256 call contract over the evaluated length (position 1) and out (position 2). *)


(* Roots whose keccak256 out is a tracked alloc(32) block. *)


(* A constant length at every keccak256 site of the root discharges the length premise. *)
Lemma kc_const_len {F} root(e u:state 64 F) q args c:map(fun a=>nth_error a 1)(allcalls(strlit "keccak256")root)=[Some(Const(n2w c))] ->
c+136<dimword 64 ->lreach root e q u ->calls_here q(strlit "keccak256")args ->
forall vs n,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 1=Some(ValWord n) ->w2n n+136<dimword 64.
Proof.
intros M Fit R Here vs n Av N1.
pose proof(site_arg _ _ e u q args 1 _ vs _ R Here M Av N1)as E1;cbn[eval]in E1;injection E1 as <-.
rewrite w2n_n2w,N.mod_small;lia.
Qed.


(* mpt_nibble_key hashes into the static mpt_hash_scratch buffer. *)


(* Offset variant of the constant alloc tracker: out = x or x+c with x+(c+32) inside the block. *)
Section OTracker.
Variable tgt:funname.
Variable pos:nat.
Definition ob_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args pos with
| Some(Var Local x)=>cmem x 32 env
| Some(Op asm.Add[Var Local x;Const c])=>cmem x(w2n c+32)env
| _=>false end else true.
Fixpoint ob(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>ob env a && ob(ck(fun k=>keeps_local k a)env)b
| If _ a b=>ob env a && ob env b
| While _ b=>ob(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ob(ck(neqv y)env)b
| DecCall y _ f args b=>ob_site env f args && ob(cbdc y f args env)b
| panLang.Call o f args=>ob_site env f args && match o with Some(_,Some(_,(key,h)))=>ob(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End OTracker.


(* compute_create2_contract_address: both keccak256 runs (into buf+53 and into h) keep every protected frame cell. *)
End Qz1253.

Module Qz1254.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Sized constant-alloc tracker: at every tgt site the destination (dpos) is a local x and the size (spos) a constant c,
   with x tracked as an alloc block of at least c bytes. *)
Section QTracker.
Variable tgt:funname.
Variables dpos spos:nat.
Definition qb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args dpos,nth_error args spos with
| Some(Var Local x),Some(Const c)=>cmem x(w2n c)env |_,_=>false end else true.
Fixpoint qb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>qb env a && qb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>qb env a && qb env b
| While _ b=>qb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>qb(ck(neqv y)env)b
| DecCall y _ f args b=>qb_site env f args && qb(cbdc y f args env)b
| panLang.Call o f args=>qb_site env f args && match o with Some(_,Some(_,(key,h)))=>qb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End QTracker.
(* memzero call contract over its evaluated dst (position 0) and size (position 1). *)




(* Root contracts: buffer_read / memzero into a constant alloc block at least as large as the constant size
   (pre_ecrecover, pre_alt_bn128_add/mul buffer_read; pre_ecrecover, pre_ripemd160, pre_alt_bn128_pairing_check,
   pre_p256verify memzero of out). *)
End Qz1254.

Module Qz1255.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Every normally-ending statement run keeps each bound local bound with the same shape. *)
Definition SP {F}(s t:state 64 F):=forall key v,FLOOKUP(locals s)key=Some v ->exists w,FLOOKUP(locals t)key=Some w /\shape_of w=shape_of v.
Lemma SP_refl {F}(s:state 64 F):SP s s.
Proof. intros k v L;exists v;auto. Qed.
Lemma SP_trans {F}(s t u:state 64 F):SP s t ->SP t u ->SP s u.
Proof. intros A B k v L;destruct(A k v L)as(w & Lw & Sw);destruct(B k w Lw)as(w' & Lw' & Sw');exists w';split;[exact Lw'|congruence]. Qed.
Lemma SP_set {F}(s:state 64 F) x v:(forall w,FLOOKUP(locals s)x=Some w ->shape_of v=shape_of w) ->SP s(set_var x v s).
Proof.
intros H k w L;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[<-|N];[exists v;split;[reflexivity|exact(H w L)]|exists w;auto].
Qed.
Lemma SP_valid {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->SP s(set_var x v s).
Proof. intro V;apply SP_set;intros w L;destruct(valid_local s x v V)as(w' & L' & S);rewrite L in L';injection L' as <-;exact S. Qed.
Lemma SP_locals {F}(s t:state 64 F):locals t=locals s ->SP s t.
Proof. intros E k v L;exists v;rewrite E;auto. Qed.
(* Scoped declaration: the inner run starts from set_var x val s and the result restores x. *)
Lemma SP_restore {F}(s u:state 64 F) x val:SP(set_var x val s)u ->SP s(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros H k v L;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(x=k))as[<-|N];[exists v;auto|].
apply H;rewrite set_var_key by exact N;exact L.
Qed.
Lemma SP_call {F}(s z:state 64 F):SP s(set_locals(locals s)z).
Proof. apply SP_locals;reflexivity. Qed.
Theorem run_keeps_shapes {F}(x:prog 64*state 64 F):forall r t,evaluate x=(r,t) ->normal_end r ->SP(snd x)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros r t E N.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->normal_end rr ->SP u v).
{ intros q u Step rr v Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D]].
- (* Dec *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
apply SP_restore with(val:=val);exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B N).
- (* Assign *) destruct(eval st e);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[|apply SP_refl].
destruct vk;[exact(SP_valid _ _ _ Vv)|apply SP_locals;reflexivity].
- (* Primitive *) destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;apply SP_refl];destruct(pan_primop _ _);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[exact(SP_valid _ _ _ Vv)|apply SP_refl].
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)_ _ L N).
+ exact(SP_trans _ _ _(Desc _ _(seq_left_run p1 p2 st)_ _ L(or_introl eq_refl))(Desc _ _(seq_right_run _ _ _ _ L)_ _ E N)).
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E N).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
destruct(negb _)eqn:Z;[|injection E as <- <-;apply SP_refl].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
assert(Dc:SP st(dec_clock st))by(apply SP_locals;reflexivity).
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_introl eq_refl))))];
try solve[exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_intror eq_refl))))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))_ _ E N))].
+ exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_introl eq_refl)))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))_ _ E N)).
- (* Call *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[apply SP_call|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|apply SP_call].
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st name val Valid)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V].
refine(SP_trans _ _ _ _(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh(proj1(bool_decide_spec _)T)V)_ _ E N)).
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st binding exn V)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
- (* DecCall *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail N)as Dt.
apply SP_restore with(val:=val);refine(SP_trans _ _ _(SP_locals _ _ eq_refl)Dt).
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;apply SP_refl].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lo;try solve[injection E as <- <-;apply SP_refl].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D|
(apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity)|
(eapply SP_trans;[apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity|apply SP_locals;reflexivity])].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
End Qz1255.

Module Qz1256.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* R2 core: loop-indexed destinations x+i*k with an unsigned constant loop guard i<+b. *)
Lemma guard_lower {F}(s:state 64 F) i(b iv g:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Cmp asm.Lower(Var Local i)(Const b))=Some(ValWord g) ->g<>n2w 0 ->w2n iv<w2n b.
Proof.
intros Li G Nz;cbn[eval]in G;rewrite Li in G;injection G as G;cbn[asm.word_cmp]in G.
destruct(word_lo iv b)eqn:Lo;[exact(proj1(WORD_LO iv b)Lo)|subst g;contradiction Nz;reflexivity].
Qed.
Lemma mul_word_eval {F}(s:state 64 F) i(iv k:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Panop Mul[Var Local i;Const k])=Some(ValWord(iv*k)%w) /\eval s(Panop Mul[Const k;Var Local i])=Some(ValWord(k*iv)%w).
Proof. intro L;split;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma wmul_small(a k:word 64):w2n a*w2n k<dimword 64 ->w2n(a*k)%w=w2n a*w2n k.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
(* The indexed destination ends within the room of x when i<b and the room covers b strides of k (n<=k). *)
Theorem idx_dest {F}(s:state 64 F) x i(p iv k a:word 64) b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->w2n p+b*w2n k<=H ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->w2n a+n<=H.
Proof.
intros Hd Lx Li Lt Ln Room E;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
(* RawRes form for an indexed store whose stored value has at most k/8 words. *)
End Qz1256.

Module Qz1257.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Reflected pointer-provenance checker: expression level ---------- *)
Definition renv:=list(varname*N).
Definition senv:=list(varname*shape).
Definition okH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+c<=H.
Fixpoint sget(se:senv)(x:varname):option shape:=match se with []=>None |(y,sh)::r=>if bool_decide(y=x) then Some sh else sget r x end.
Definition sok {F}(se:senv)(s:state 64 F):=forall x sh,sget se x=Some sh ->exists v,FLOOKUP(locals s)x=Some v /\shape_of v=sh.
Fixpoint aget(env:renv)(x:varname):option N:=match env with []=>None |(y,c)::r=>if bool_decide(y=x) then Some c else aget r x end.
Lemma aget_in env x c:aget env x=Some c ->In(x,c)env.
Proof. induction env as[|[y d]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
(* Constant folding of sizes. *)
Fixpoint cval(e:exp 64):option(word 64):=match e with
| Const w=>Some w
| Op asm.Add[a;b]=>match cval a,cval b with Some x,Some y=>Some(x+y)%w |_,_=>None end
| Panop Mul[a;b]=>match cval a,cval b with Some x,Some y=>Some(x*y)%w |_,_=>None end
| _=>None end.
Lemma cval_sound {F}(s:state 64 F):forall e w,cval e=Some w ->eval s e=Some(ValWord w).
Proof.
fix IH 1;intros e w0 Cv;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[cval]in Cv;try discriminate Cv.
- injection Cv as <-;reflexivity.
- destruct bop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct pop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);reflexivity.
Qed.
Fixpoint pform(e:exp 64):option(varname*N):=match e with
| Var Local x=>Some(x,0)
| Op asm.Add[e1;e2]=>match pform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match pform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma pform_sound {F}(s:state 64 F):forall e x c a,pform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[pform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(cval_sound s e2 w C2),(cval_sound s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(cval_sound s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
Definition ptr_ok(env:renv)(e:exp 64)(n:N):bool:=match pform e with Some(x,c)=>cmem x(c+n)env |None=>false end.
Lemma cmem_in x n env:cmem x n env=true ->exists c,In(x,c)env /\n<=c.
Proof.
unfold cmem;intro Q;apply existsb_exists in Q as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x';exists c';auto.
Qed.
Lemma ptr_sound {F} H env(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
(* ---------- R3 core: static (global-based) destinations ---------- *)
Fixpoint gform(e:exp 64):option(varname*N):=match e with
| Var Global g=>Some(g,0)
| Op asm.Add[e1;e2]=>match gform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match gform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma gform_sound {F}(s:state 64 F):forall e x c a,gform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(globals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[gform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(cval_sound s e2 w C2),(cval_sound s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(cval_sound s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
(* Static-table rule: global g holds an address with room c below H. *)
Definition okG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->w2n p+c<=H.
Definition gptr_ok(stat:renv)(e:exp 64)(n:N):bool:=match gform e with Some(g,c)=>cmem g(c+n)stat |None=>false end.
Lemma gptr_sound {F} H stat(s:state 64 F) e n a:H<dimword 64 ->okG H stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
(* Static size (in words) of a stored value. *)
Definition is_const(e:exp 64):bool:=match e with Const _=>true |_=>false end.
Definition vsize(se:senv)(e:exp 64):option N:=match e with
| Const _=>Some 1
| Var Local x=>match sget se x with Some sh=>if is_wf_shape_nil sh then Some(size_of_shape sh) else None |None=>None end
| panLang.RStruct es=>if forallb is_const es then Some(N.of_nat(length es)) else None
| panLang.Load sh _=>if is_wf_shape_nil sh then Some(size_of_shape sh) else None
| Op _ _|Panop _ _|Cmp _ _ _|Shift _ _ _|LoadByte _|Load32 _=>Some 1
| _=>None end.
Lemma consts_flatten {F}(s:state 64 F) es vs:forallb is_const es=true ->extra.OPT_MMAP(eval s)es=Some vs ->LENGTH(FLAT(MAP flatten vs))=N.of_nat(length es).
Proof.
revert vs;induction es as[|e0 es IH];intros vs A M;cbn[extra.OPT_MMAP]in M.
- injection M as <-;reflexivity.
- cbn[forallb]in A;apply andb_true_iff in A as(A0 & A1);destruct e0;try discriminate A0.
cbn[eval]in M;destruct(extra.OPT_MMAP(eval s)es)as[vs'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
pose proof(IH vs' A1 eq_refl)as I;simpl;rewrite I;lia.
Qed.
Lemma vsize_sound {F} se(s:state 64 F) e vv n:sok se s ->eval s e=Some vv ->vsize se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[c|vk x|es| | | |sh e1| | | | | | | | |];try discriminate V;
try solve[cbn[vsize]in V;injection V as <-;cbn[eval]in E;
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);
try discriminate E;
repeat match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[|discriminate E] end;
injection E as <-;reflexivity].
- destruct vk;try discriminate V;cbn[vsize]in V.
destruct(sget se x)as[sh|]eqn:G;[|discriminate V];destruct(is_wf_shape_nil sh)eqn:Wf;[|discriminate V];injection V as <-.
destruct(So _ _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E;injection E as ->.
rewrite length_flatten_eq_size_of_shape by(rewrite Sw;exact Wf);rewrite Sw;reflexivity.
- cbn[vsize]in V;destruct(forallb is_const es)eqn:A;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(extra.OPT_MMAP(eval s)es)as[vs|]eqn:M;[|discriminate E];injection E as <-.
cbn[flatten];exact(consts_flatten s es vs A M).
- cbn[vsize]in V;destruct(is_wf_shape_nil sh)eqn:Wf;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e1)as[[[w]| |]|];try discriminate E.
pose proof(mem_load_some_shape_eq _ _ _ _ _ _ E)as Sh.
rewrite length_flatten_eq_size_of_shape by(rewrite Sh;exact Wf);rewrite Sh;reflexivity.
Qed.
Lemma misses_below(a dst:word 64) ws:w2n dst+8*LENGTH ws<=w2n a ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le;cbn[misses_words];[exact I|].
cbn[LENGTH]in Le;pose proof(w2n_lt a)as La;change(dimword 64)with 18446744073709551616 in La.
split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia);
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Definition cbdc2(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.
(* ---------- Reflected checker: statement level ---------- *)
Section Prov.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
(* Index facts: (i,b) means local i holds a word below b. *)
Definition okIx {F}(ix:renv)(s:state 64 F):=forall i b iv,In(i,b)ix ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b.
Lemma okIx_keep {F} ix pr(s u:state 64 F):okIx ix s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okIx(ck pr ix)u.
Proof. intros O K x c p I L;destruct(ck_sub pr ix x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Definition ipat(e:exp 64):option(varname*varname*word 64*bool):=match e with
| Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]=>Some(x,i,k,true)
| Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]=>Some(x,i,k,false)
| _=>None end.
Lemma ipat_sound e x i k o:ipat e=Some(x,i,k,o) ->
e=(if o then Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]] else Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]).
Proof.
unfold ipat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);
injection P as <- <- <- <-;reflexivity.
Qed.
Definition iptr_ok(env ix:renv)(e:exp 64)(n:N):bool:=match ipat e with
| Some(x,i,k,_)=>(n<=?w2n k) && existsb(fun ib=>bool_decide(fst ib=i) && cmem x(snd ib*w2n k)env)ix |None=>false end.
Definition ptr_ok2(env ix:renv)(e:exp 64)(n:N):bool:=ptr_ok env e n || iptr_ok env ix e n || gptr_ok stat e n.
Lemma ptr2_sound {F} H env ix(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okIx ix s ->okG H stat s ->ptr_ok2 env ix e n=true ->
eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(gptr_sound H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_sound H env s e n a Hd O P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_dest s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(nia)_).
destruct o;[left|right];exact E.
Qed.
Definition gpat(g:exp 64):option(varname*word 64):=match g with Cmp asm.Lower(Var Local i)(Const c)=>Some(i,c) |_=>None end.
Lemma gpat_sound g i c:gpat g=Some(i,c) ->g=Cmp asm.Lower(Var Local i)(Const c).
Proof. unfold gpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition ixadd(g:exp 64)(ix:renv):renv:=match gpat g with Some(i,c)=>(i,w2n c)::ix |None=>ix end.
Lemma ixadd_ok {F} g ix(s:state 64 F) w:okIx ix s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->okIx(ixadd g ix)s.
Proof.
intros O G Nz;unfold ixadd;destruct(gpat g)as[[i c]|]eqn:Gp;[|exact O].
pose proof(gpat_sound g i c Gp)as ->.
intros i' b iv[Eq|I] L;[injection Eq as <- <-;exact(guard_lower s i c iv w L G Nz)|exact(O _ _ _ I L)].
Qed.
Definition callok(env ix:renv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f args with Some rs=>forallb(fun r=>ptr_ok2 env ix(fst r)(snd r))rs |None=>false end
else inS f && forallb(fun jr=>match nth_error args(fst jr)with Some e=>ptr_ok2 env ix e(snd jr) |None=>false end)(spec f).
Definition decenv(y:varname)(e:exp 64)(env:renv):renv:=let e':=ck(neqv y)env in
match pform e with Some(x,c)=>match aget env x with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end
|None=>match gform e with Some(g,c)=>match aget stat g with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end |None=>e' end end.
Definition srem(k:varname)(se:senv):senv:=filter(fun p=>negb(bool_decide(fst p=k)))se.
Fixpoint chk(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chk se env ix a && chk se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chk se env ix a && chk se env ix b
| While g b=>chk se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chk((y,sh)::se)(decenv y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok env ix f args && chk((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok env ix f args && match o with Some(_,Some(_,(key,h)))=>chk(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 env ix de(8*n) |None=>false end end
| StoreByte de _=>ptr_ok2 env ix de 1
| _=>true end.
Lemma okH_keep {F} H env pr(s u:state 64 F):okH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma sok_SP {F} se(s u:state 64 F):sok se s ->SP s u ->sok se u.
Proof. intros So Sp x sh G;destruct(So x sh G)as(v & L & Sv);destruct(Sp x v L)as(w & Lw & Sw);exists w;split;[exact Lw|congruence]. Qed.
Lemma sok_cons {F} se(s:state 64 F) y sh val:sok se s ->shape_of val=sh ->sok((y,sh)::se)(set_var y val s).
Proof.
intros So Sv x sh' G;cbn[sget]in G;destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst x;injection G as <-;exists val;split;[exact(setv_here _ _ _)|exact Sv].
- assert(N:y<>x)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
destruct(So x sh' G)as(v & L & Sv');exists v;split;[rewrite setv_other by exact N;exact L|exact Sv'].
Qed.
Lemma sget_srem k se x:sget(srem k se)x=if bool_decide(k=x) then None else sget se x.
Proof.
unfold srem;induction se as[|[y sh]r IH];[cbn;destruct(bool_decide(k=x));reflexivity|].
cbn[filter fst];destruct(bool_decide(y=k))eqn:Byk;cbn[negb].
- apply bool_decide_spec in Byk;subst y;rewrite IH;destruct(bool_decide(k=x))eqn:B;[reflexivity|];cbn[sget];rewrite B;reflexivity.
- cbn[sget];destruct(bool_decide(y=x))eqn:Byx.
+ apply bool_decide_spec in Byx;subst y;destruct(bool_decide(k=x))eqn:B;[|reflexivity].
apply bool_decide_spec in B;subst k;rewrite bool_decide_eq_true_2 in Byk by reflexivity;discriminate Byk.
+ rewrite IH;reflexivity.
Qed.
Lemma sok_rem {F} se(s u:state 64 F) k:sok se s ->(forall x,x<>k ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->sok(srem k se)u.
Proof.
intros So K x sh G;rewrite sget_srem in G;destruct(bool_decide(k=x))eqn:B;[discriminate G|].
assert(N:x<>k)by(intro Q;subst;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B).
rewrite(K x N);exact(So x sh G).
Qed.
Lemma decenv_ok {F} H env(s:state 64 F) x e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->eval s e0=Some val ->okH H(decenv x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:okH H(ck(neqv x)env)(set_var x val s))by(apply(okH_keep H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
Qed.
Section Act.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chk_step se env ix p(s:state 64 F) q u:lreach b e p s ->chk se env ix p=true ->okH H env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- (* Dec *) exists((x,sh)::se),(decenv x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|exact(sok_cons se s x sh val So(eq_sym H1))]]].
+ exact(decenv_ok H env s x e0 val Hd O(HG _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
- exists se,env,ix;split;[tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !ck_idem;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))]] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|split;[|split]].
3:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
Qed.
Theorem chk_sound se env ix q(u:state 64 F):chk se env ix b=true ->okH H env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Oi' & S');exact(chk_step se' env' ix' p s q u R A' O' Oi' S' L).
Qed.
End Act.
(* Site consequences of a passing check. *)
Lemma store_site {F} H se env ix de dv(s:state 64 F) dst v:H<dimword 64 ->chk se env ix(panLang.Store de dv)=true ->ev_offset de=None ->okH H env s ->okIx ix s ->okG H stat s ->sok se s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Og So D V;cbn[chk]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);exact(ptr2_sound H env ix s de(8*n)dst Hd O Oi Og A D).
Qed.
Lemma byte_site {F} H se env ix de dv(s:state 64 F) dst:H<dimword 64 ->chk se env ix(StoreByte de dv)=true ->okH H env s ->okIx ix s ->okG H stat s ->
eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Og D;cbn[chk]in A;exact(ptr2_sound H env ix s de 1 dst Hd O Oi Og A D). Qed.
Lemma callok_of se env ix q f args:chk se env ix q=true ->calls_here q f args ->callok env ix f args=true.
Proof. intros A Here;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[chk]in A;apply andb_true_iff in A;tauto. Qed.
Lemma wcall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=true ->okH H env s ->okIx ix s ->okG H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(ptr2_sound H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma scall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=false ->okH H env s ->okIx ix s ->okG H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_sound H env ix s x r a Hd O Oi Og P E).
Qed.
(* ---------- Inter-procedural level: explicit span contracts at call entries ---------- *)
Definition params(f:funname):list(varname*shape):=match FLOOKUP guest_table f with Some(ps,_)=>ps |None=>[] end.
Definition pname(f:funname)(j:nat):varname:=match nth_error(params f)j with Some(x,_)=>x |None=>strlit "" end.
Definition env0(f:funname):renv:=map(fun jr=>(pname f(fst jr),snd jr))(spec f).
Definition fcheck(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chk ps(env0 f)[] bd |None=>false end.
End Prov.
Lemma zip_notin(fm:fmap varname(v 64)) ks vs k:~In k ks ->FLOOKUP(fm |++ ZIP(ks,vs))k=FLOOKUP fm k.
Proof.
revert fm vs;induction ks as[|k0 ks IH];intros fm vs N;[reflexivity|];destruct vs as[|v0 vs];[reflexivity|].
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=FLOOKUP fm k).
rewrite IH by(intro I;exact(N(or_intror I)));rewrite FLOOKUP_UPDATE;destruct(decide(k0=k))as[<-|_];[contradiction(N(or_introl eq_refl))|reflexivity].
Qed.
Lemma zip_nth(fm:fmap varname(v 64)) ks vs j k:NoDup ks ->length ks=length vs ->nth_error ks j=Some k ->FLOOKUP(fm |++ ZIP(ks,vs))k=nth_error vs j.
Proof.
revert fm vs j;induction ks as[|k0 ks IH];intros fm vs j Nd Ln Nj;[destruct j;discriminate Nj|].
destruct vs as[|v0 vs];[discriminate Ln|];cbn in Ln;injection Ln as Ln;inversion Nd as[|? ? Nin Nd'];subst.
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=nth_error(v0::vs)j).
destruct j as[|j];cbn in Nj;cbn[nth_error].
- injection Nj as <-;rewrite zip_notin by exact Nin;rewrite FLOOKUP_UPDATE;destruct(decide(k0=k0))as[_|Q];[reflexivity|contradiction Q;reflexivity].
- exact(IH _ vs j Nd' Ln Nj).
Qed.
Lemma sget_nth se x sh:sget se x=Some sh ->exists j,nth_error se j=Some(x,sh).
Proof.
induction se as[|[y sh0]r IH];cbn[sget];[discriminate|];destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst;intro E;injection E as ->;exists O;reflexivity.
- intro G;destruct(IH G)as(j & Nj);exists(S j);exact Nj.
Qed.
Lemma rel_nth(ps:list(varname*shape))(vs:list(v 64)) j p v:LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->
nth_error ps j=Some p ->nth_error vs j=Some v ->snd p=shape_of v.
Proof.
intro R;revert j;induction R as[|p0 v0 ps0 vs0 Hd Tl IH];intros j Np Nv;[destruct j;discriminate Np|].
destruct j;cbn in Np,Nv;[injection Np as <-;injection Nv as <-;exact Hd|exact(IH j Np Nv)].
Qed.
Lemma rel_len(ps:list(varname*shape))(vs:list(v 64)):LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->length ps=length vs.
Proof. induction 1;cbn;congruence. Qed.
Lemma mmap_nth_rev {A B}(f:A->option B) xs ys k y:extra.OPT_MMAP f xs=Some ys ->nth_error ys k=Some y ->exists x,nth_error xs k=Some x /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;cbn[extra.OPT_MMAP]in M;[injection M as <-;destruct k;discriminate N|].
destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists x0;auto|exact(IH ys' k eq_refl N)].
Qed.
Section Entry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_ok {F} H(s:state 64 F) f args bd ls rt:H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
chk isW wreq spec inS stat(params f)(env0 spec f)[] bd=true /\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp;unfold lookup_code in L;rewrite C in L.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split.
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
Qed.
End Entry.

(* ---------- Whole-run soundness over checked activations ---------- *)
Section Global.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
(* act b0 e0 q u: site q at state u lies in the activation of body b0 entered at e0, reached through non-summarized calls. *)
Inductive act:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| act0 q u:lreach rb start q u ->act rb start q u
| act1 b0 e0 p s f args bd ls rt q u:act b0 e0 p s ->calls_here p f args ->isW f=false ->entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->act bd(set_locals ls(dec_clock s))q u.
Lemma reached_lreach p(s:state 64 F) q u:reached rb start p s ->lreach p s q u ->reached rb start q u.
Proof. intros Rp R;induction R as[|p0 s0 q0 u0 R IH L];[exact Rp|exact(reached_child _ _ _ _ _ _ IH(lchild_child _ _ _ _ L))]. Qed.
Lemma call_child p(s:state 64 F) f args bd ls rt:calls_here p f args ->entry_call s f args bd ls rt ->child_run p s bd(set_locals ls(dec_clock s)).
Proof. intros Here En;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
Lemma act_reached b0 e0 q(u:state 64 F):act b0 e0 q u ->reached rb start q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here _ En R].
- exact(reached_lreach rb start q u(reached_root _ _)R).
- exact(reached_lreach _ _ q u(reached_child _ _ _ _ _ _ IH(call_child p s f args bd ls rt Here En))R).
Qed.
Lemma act_step b0 e0 p(s:state 64 F) q u:act b0 e0 p s ->lchild p s q u ->act b0 e0 q u.
Proof.
intros A L;destruct A as[q0 u0 R|b1 e1 p0 s0 f args bd ls rt q0 u0 A0 Here Wf En R];
[apply act0;exact(lrs _ _ _ _ _ _ R L)|exact(act1 _ _ _ _ _ _ _ _ _ _ _ A0 Here Wf En(lrs _ _ _ _ _ _ R L))].
Qed.
Lemma okIx_nil {G}(x:state 64 G):okIx [] x.
Proof. intros i b iv I;destruct I. Qed.
Theorem act_sound b0 e0 q(u:state 64 F):act b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chk_sound isW wreq spec inS stat H rb start C Hd HS _ _ se0 en0 [] q u Root Ro(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
destruct(scall_site isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s(act_reached _ _ _ _ A)))as(Si & Bds).
pose proof(path_code _ _ C _ _(act_reached _ _ _ _ A))as Cs.
destruct(entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
refine(chk_sound isW wreq spec inS stat H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] q u Ab Ob(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
(* Every reached site is in a checked activation, or inside a reached summarized (W) call. *)
Theorem reached_split q(u:state 64 F):reached rb start q u ->(exists b0 e0,act b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act b0 e0 p s /\calls_here p f args /\isW f=true /\entry_call s f args bd ls rt /\
reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step].
- left;exists rb,start;apply act0,lr0.
- destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rw)].
+ destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)];[left;exists b0,e0;exact(act_step _ _ _ _ _ _ A L)|].
destruct(isW f)eqn:Wf;[right;exists b0,e0,p,s,f,args,q,ls,rt;repeat split;try assumption;apply reached_root|].
left;exists q,(set_locals ls(dec_clock s));exact(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En(lr0 _ _)).
+ right;exists b0,e0,p0,s0,f,args,bd,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ Rw Step).
Qed.
(* Site consequences. *)
Theorem act_store b0 e0 de dv(s:state 64 F) dst v:act b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof. intros A K D V;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(store_site isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(act_reached _ _ _ _ A))Sp D V). Qed.
Theorem act_byte b0 e0 de dv(s:state 64 F) dst:act b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros A D;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(byte_site isW wreq spec inS stat H se env ix de dv s dst Hd Ap Op Oip(HGall _ _(act_reached _ _ _ _ A))D). Qed.
Theorem act_wcall b0 e0 q(s:state 64 F) f args:act b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp).
exact(wcall_site isW wreq spec inS stat H env ix f args s Hd(callok_of isW wreq spec inS stat se env ix q f args Ap Here)Wf Op Oip(HGall _ _(act_reached _ _ _ _ A))).
Qed.
(* The RawRes form: with H<=rec every checked raw store misses the protected frame cells. *)


End Global.
End Qz1257.

Module Qz1258.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A static table stays valid along a run whose global keys are preserved. *)
Lemma okG_transfer {F} H stat(s u:state 64 F):okG H stat s ->(forall g c,In(g,c)stat ->FLOOKUP(globals u)g=FLOOKUP(globals s)g) ->okG H stat u.
Proof. intros O K g c p I L;rewrite(K g c I)in L;exact(O g c p I L). Qed.
(* ---------- Globals assigned from alloc(const) within one activation (bn254_init) ---------- *)


Definition gapat(a:prog 64):option(varname*exp 64):=match a with
| panLang.Call(Some(Some(Global,g),None))f[x]=>if bool_decide(f=strlit "alloc") then Some(g,x) else None |_=>None end.
Lemma gapat_sound a g x:gapat a=Some(g,x) ->a=panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x].
Proof.
unfold gapat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz eqn:?;try discriminate P end).
all:try(injection P as <- <-;match goal with B:bool_decide _=true |- _=>apply bool_decide_spec in B;subst;reflexivity end).
Qed.
Definition gk(d:nat)(k:varname)(p:prog 64):bool:=call_global_check k(preserves_key k d)p.
Definition gpost(d:nat)(a:prog 64)(env:renv):renv:=match gapat a with
| Some(g,x)=>let e':=ck(fun k=>negb(bool_decide(k=g)) && preserves_key k d(strlit "alloc"))env in
match cval x with Some c=>(g,w2n c)::e' |None=>e' end
| None=>ck(fun k=>gk d k a)env end.
Fixpoint gtrack(d:nat)(env:renv)(p:prog 64):bool:=match p with
| Seq a b=>gtrack d env a && gtrack d(gpost d a env)b
| If _ a b=>gtrack d env a && gtrack d env b
| While _ b=>gtrack d(ck(fun k=>gk d k b)env)b
| Dec _ _ _ b=>gtrack d env b
| DecCall _ _ f _ b=>gtrack d(ck(fun k=>preserves_key k d f)env)b
| panLang.Call o f _=>match o with Some(_,Some(_,(_,h)))=>gtrack d(ck(fun k=>preserves_key k d f)env)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match gform de,vsize [] dv with Some(g,c),Some n=>cmem g(c+8*n)env |_,_=>false end end
| StoreByte de _=>match gform de with Some(g,c)=>cmem g(c+1)env |None=>false end
| _=>true end.


Section GT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.








End GT.


(* bn254_init: every raw store lands in its own alloc(6*64) / alloc(44*8) table block, below scratchStart. *)
End Qz1258.

Module Qz1259.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Static rooms used by the checker, with the single initializer that assigns each static. *)
Definition statT:renv:=[(strlit "u256_ws",640);(strlit "sha_pad",128);(strlit "pre_hdr_buf",96);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition stat_init(g:varname):list funname:=
if bool_decide(g=strlit "u256_ws") then[strlit "u256_ws_init"]
else if bool_decide(g=strlit "sha_pad") then[strlit "sha256_init"]
else if bool_decide(g=strlit "pre_hdr_buf") then[strlit "evm_init"]
else if bool_decide(g=strlit "b2_v") then[strlit "blake2_init"]
else[strlit "ripemd160_init"].
Definition sallow(g:varname)(f:funname):bool:=negb(memb f(strlit "main"::stat_init g)).
(* Closed allow-sets: every guest function except g's initializer and main keeps g (vm). *)
Example stat_closed:forallb(fun gc=>forallb(entry_ok(fst gc)(sallow(fst gc)))(functions guestAst))statT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma stat_closed_g g c:In(g,c)statT ->forallb(entry_ok g(sallow g))(functions guestAst)=true.
Proof. intro I;pose proof stat_closed as A;rewrite forallb_forall in A;exact(A(g,c)I). Qed.
(* Reached-site obligation from the startup obligation: a root that keeps every static (vm per root) preserves okG. *)
Definition root_keeps(rb:prog 64):bool:=forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))rb)statT.
Theorem okG_reached {F} H rb(start:state 64 F):code start=guest_table ->root_keeps rb=true ->okG H statT start ->
forall q u,reached rb start q u ->okG H statT u.
Proof.
intros C K O q u R;apply(okG_transfer H statT start u O);intros g c I.
assert(Kg:keeps_key g(sallow g)rb=true)by(unfold root_keeps in K;rewrite forallb_forall in K;exact(K(g,c)I)).
exact(proj2(reached_keeps_key g(sallow g)(stat_closed_g g c I)rb start q u C Kg R)).
Qed.
End Qz1259.

Module Qz125a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Interval facts for word locals ---------- *)
Definition ienv:=list(varname*(N*N)).
Fixpoint iget(ie:ienv)(x:varname):option(N*N):=match ie with []=>None |(y,b)::r=>if bool_decide(y=x) then Some b else iget r x end.
Definition iok {F}(ie:ienv)(s:state 64 F):=forall x lo hi,In(x,(lo,hi))ie ->exists w,FLOOKUP(locals s)x=Some(ValWord w) /\lo<=w2n w<=hi.
Lemma iget_in ie x b:iget ie x=Some b ->In(x,b)ie.
Proof. induction ie as[|[y c]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
(* Relational facts (x,y): local y holds a word not above local x. *)
Definition rok {F}(rl:list(varname*varname))(s:state 64 F):=forall x y wx wy,In(x,y)rl ->
FLOOKUP(locals s)x=Some(ValWord wx) ->FLOOKUP(locals s)y=Some(ValWord wy) ->w2n wy<=w2n wx.
Definition W64:N:=18446744073709551616.
Definition W63:N:=9223372036854775808.
Fixpoint aev(ie:ienv)(rl:list(varname*varname))(e:exp 64):option(N*N):=match e with
| Const c=>Some(w2n c,w2n c)
| Var Local x=>iget ie x
| Op asm.Add[a;b]=>match aev ie rl a,aev ie rl b with Some(la,ha),Some(lb,hb)=>if ha+hb<?W64 then Some(la+lb,ha+hb) else None |_,_=>None end
| Op asm.Sub[a;b]=>match aev ie rl a,aev ie rl b with
| Some(la,ha),Some(lb,hb)=>if hb<=?la then Some(la-hb,ha-lb) else
match a,b with Var Local x,Var Local y=>if existsb(fun p=>bool_decide(fst p=x) && bool_decide(snd p=y))rl then Some(0,ha-lb) else None |_,_=>None end
|_,_=>None end
| Panop Mul[a;Const k]=>match aev ie rl a with Some(la,ha)=>if ha*w2n k<?W64 then Some(la*w2n k,ha*w2n k) else None |None=>None end
| _=>None end.
Lemma aev_sound {F} ie rl(s:state 64 F):iok ie s ->rok rl s ->forall e lo hi v,aev ie rl e=Some(lo,hi) ->eval s e=Some v ->
exists w,v=ValWord w /\lo<=w2n w<=hi.
Proof.
intros O R;fix IH 1;intros e lo hi v A E;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[aev]in A;try discriminate A.
- injection A as <- <-;cbn[eval]in E;injection E as <-;exists c;split;[reflexivity|lia].
- destruct vk;try discriminate A;destruct(O x lo hi(iget_in _ _ _ A))as(w & L & B);cbn[eval]in E;rewrite L in E;injection E as <-;exists w;auto.
- destruct bop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
+ destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
destruct(ha+hb<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as <- <-.
destruct(add_inputs _ _ _ _ E)as(wa & wb & Ea & Eb & ->).
destruct(IH a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-;destruct(IH b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
exists(wa+wb)%w;split;[reflexivity|];rewrite wadd by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa & -> & Ba);destruct(IH b lb hb _ Ab Eb)as(xb & -> & Bb).
cbn in E;injection E as <-.
assert(Sub:forall lo' hi',lo'<=w2n xa-w2n xb<=hi' ->w2n xb<=w2n xa ->exists w,ValWord(word_sub xa xb)=ValWord w /\lo'<=w2n w<=hi').
{ intros lo' hi' Bd Le;exists(word_sub xa xb);split;[reflexivity|];rewrite word_sub_w2n;[lia|apply WORD_LS;exact Le]. }
destruct(hb<=?la)eqn:Hl;[apply N.leb_le in Hl;injection A as <- <-;apply Sub;lia|].
destruct a as[ |vka xa'| | | | | | | | | | | | | |];try discriminate A;destruct vka;try discriminate A;
destruct b as[ |vkb xb'| | | | | | | | | | | | | |];try discriminate A;destruct vkb;try discriminate A.
destruct(existsb _ rl)eqn:Ex;[|discriminate A];injection A as <- <-.
apply existsb_exists in Ex as([x0 y0] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1,Q2;cbn in Q1,Q2;subst.
cbn[eval]in Ea,Eb;pose proof(R _ _ _ _ I Ea Eb)as Le;apply Sub;lia.
- destruct pop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
2:{ destruct b;discriminate A. }
destruct b as[k| | | | | | | | | | | | | | |];try discriminate A.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(ha*w2n k<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as <- <-.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa & -> & Ba);cbn in E;injection E as <-.
exists(xa*k)%w;split;[reflexivity|];rewrite wmul_small by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
(* ---------- Environment operations ---------- *)
Definition ikill(x:varname)(ie:ienv):ienv:=filter(fun p=>negb(bool_decide(fst p=x)))ie.
Definition iset(ie:ienv)(x:varname)(b:N*N):ienv:=(x,b)::ikill x ie.
Definition iassign(ie:ienv)(rl:list(varname*varname))(x:varname)(e:exp 64):ienv:=
match aev ie rl e with Some b=>iset ie x b |None=>ikill x ie end.
Definition ijoin(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with Some(l2,h2)=>[(fst p,(N.min(fst(snd p))l2,N.max(snd(snd p))h2))] |None=>[] end)a.
Definition isub(a b:ienv):bool:=forallb(fun p=>match iget a(fst p)with Some(l,h)=>(fst(snd p)<=?l) && (h<=?snd(snd p)) |None=>false end)b.
Definition ikeep(pr:varname->bool)(ie:ienv):ienv:=filter(fun p=>pr(fst p))ie.
Lemma iok_filter {F} pr ie(s u:state 64 F):iok ie s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikeep pr ie)u.
Proof. intros O K x lo hi I;unfold ikeep in I;apply filter_In in I as(I & P);cbn in P;rewrite(K x P);exact(O x lo hi I). Qed.
Lemma iok_kill {F} x ie(s u:state 64 F):iok ie s ->(forall k,k<>x ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikill x ie)u.
Proof.
intros O K y lo hi I;unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(N:y<>x)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite(K y N);exact(O y lo hi I).
Qed.
Lemma iok_set {F} x b ie(s:state 64 F) w:iok ie s ->fst b<=w2n w<=snd b ->iok(iset ie x b)(set_var x(ValWord w)s).
Proof.
intros O B y lo hi[Eq|I].
- injection Eq as <- Eb;subst b;exists w;split;[exact(setv_here _ _ _)|exact B].
- unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(N:x<>y)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite setv_other by exact N;exact(O y lo hi I).
Qed.
Lemma iok_join_l {F} a b(s:state 64 F):iok a s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l1 h1 Ia)as(w & L & B);exists w;split;[exact L|lia].
Qed.
Lemma iok_join_r {F} a b(s:state 64 F):iok b s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|]eqn:G;[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l2 h2(iget_in _ _ _ G))as(w & L & B);exists w;split;[exact L|lia].
Qed.
Lemma iok_sub {F} a b(s:state 64 F):isub a b=true ->iok a s ->iok b s.
Proof.
intros Sb O x lo hi I;unfold isub in Sb;rewrite forallb_forall in Sb;pose proof(Sb _ I)as P;cbn in P.
destruct(iget a x)as[[l h]|]eqn:G;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(O x l h(iget_in _ _ _ G))as(w & L & B);exists w;split;[exact L|lia].
Qed.
(* ---------- Guard refinement ---------- *)
Section Post.
Variable rl:list(varname*varname).
Definition refT(g:exp 64)(ie:ienv):ienv:=match g with
| Cmp asm.Lower a b=>
let ie1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy) else ie |_,_=>ie end |_=>ie end in
match a with Var Local x=>match aev ie rl b,iget ie1 x with Some(_,hb),Some(lx,hx)=>if(1<=?hb) && (lx<=?hb-1) then iset ie1 x(lx,N.min hx(hb-1)) else ie1 |_,_=>ie1 end |_=>ie1 end
| Cmp asm.Less(Var Local x)b=>match aev ie rl b,iget ie x with
| Some(_,hb),Some(lx,hx)=>if(hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1) then iset ie x(lx,N.min hx(hb-1)) else ie |_,_=>ie end
| _=>ie end.
Lemma lower_true {F}(s:state 64 F) a b w:eval s(Cmp asm.Lower a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\w2n va<w2n vb.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lo va vb)eqn:Lo;[exact(proj1(WORD_LO va vb)Lo)|subst w;contradiction Nz;reflexivity].
Qed.
Lemma less_true {F}(s:state 64 F) a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Lemma lt_small(va vb:word 64):word_lt va vb=true ->w2n va<W63 ->w2n vb<W63 ->w2n va<w2n vb.
Proof.
intros Lt A B;rewrite word_lt_Zs in Lt;unfold Zs in Lt;change(INT_MIN 64)with W63 in Lt;unfold W63 in *.
destruct(N.leb_spec 9223372036854775808(w2n va));[lia|];destruct(N.leb_spec 9223372036854775808(w2n vb));[lia|].
apply Z.ltb_lt in Lt;lia.
Qed.
Lemma refT_ok {F} g ie(s:state 64 F) w:iok ie s ->rok rl s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->iok(refT g ie)s.
Proof.
intros O R G Nz;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
2:{ destruct(less_true s a b w G Nz)as(va & vb & Ea & Eb & Lt).
cbn[refT];destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O].
destruct((hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1))eqn:Cond;[|exact O].
repeat rewrite andb_true_iff in Cond;destruct Cond as(((C1 & C2) & _) & _);apply N.ltb_lt in C1,C2.
destruct(aev_sound ie rl s O R b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
destruct(O x lx hx(iget_in _ _ _ Gx))as(wx & Lx & Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
pose proof(lt_small va vb Lt ltac:(lia) ltac:(lia)) as Ltn.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I). }
destruct(lower_true s a b w G Nz)as(va & vb & Ea & Eb & Lt).
cbn[refT].
set(I1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy) else ie |_,_=>ie end |_=>ie end).
assert(O1:iok I1 s).
{ unfold I1;destruct b as[ |vk y| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|exact O];destruct(iget ie y)as[[ly hy]|]eqn:Gy;[|exact O];destruct(la+1<=?hy)eqn:Le;[|exact O].
apply N.leb_le in Le;destruct(aev_sound ie rl s O R a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-.
destruct(O y ly hy(iget_in _ _ _ Gy))as(wy & Ly & By);cbn[eval]in Eb;rewrite Ly in Eb;injection Eb as ->.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists vb;split;[exact Ly|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I). }
clearbody I1.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O1;destruct vk;try exact O1.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O1].
destruct(iget I1 x)as[[lx hx]|]eqn:Gx;[|exact O1];destruct((1<=?hb) && (lx<=?hb-1))eqn:C;[|exact O1].
apply andb_true_iff in C as(_ & C);apply N.leb_le in C.
destruct(aev_sound ie rl s O R b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
destruct(O1 x lx hx(iget_in _ _ _ Gx))as(wx & Lx & Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O1 z lo hi I).
Qed.
(* else-branch of x==c: x<>c raises the lower bound when it equals c. *)
Definition refF(g:exp 64)(ie:ienv):ienv:=match g with
| Cmp asm.Equal(Var Local x)(Const c)=>match iget ie x with Some(lx,hx)=>if(lx=?w2n c) && (lx+1<=?hx) then iset ie x(lx+1,hx) else ie |None=>ie end
| _=>ie end.
Lemma refF_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refF g ie)s.
Proof.
intros O G;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O;destruct b as[c| | | | | | | | | | | | | | |];try exact O.
cbn[refF];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O];destruct((lx=?w2n c) && (lx+1<=?hx))eqn:C;[|exact O].
apply andb_true_iff in C as(C1 & C2);apply N.eqb_eq in C1;apply N.leb_le in C2.
destruct(O x lx hx(iget_in _ _ _ Gx))as(wx & Lx & Bx).
cbn[eval]in G;rewrite Lx in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Ne:wx<>c)by(intro Q;subst;rewrite bool_decide_eq_true_2 in G by reflexivity;vm_compute in G;discriminate G).
assert(Nw:w2n wx<>w2n c)by(intro Q;apply Ne;apply w2n_11;exact Q).
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists wx;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I).
Qed.
End Post.
(* ---------- Statement post-condition ---------- *)
(* Widening: a growing upper bound jumps to the word maximum, a shrinking lower bound to 0. *)
Definition iwiden(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with
| Some(l2,h2)=>[(fst p,(if l2<?fst(snd p) then 0 else fst(snd p),if snd(snd p)<?h2 then(if h2<?W63 then W63-1 else W64-1)else snd(snd p)))] |None=>[] end)a.
Lemma iok_widen {F} a b(s:state 64 F):iok a s ->iok(iwiden a b)s.
Proof.
intros O x lo hi I;unfold iwiden in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l1 h1 Ia)as(w & L & B);exists w;split;[exact L|].
pose proof(w2n_lt w)as Lw;change(dimword 64)with 18446744073709551616 in Lw;unfold W64.
destruct(l2<?l1);destruct(N.ltb_spec h1 h2);try destruct(N.ltb_spec h2 W63);unfold W63 in *;lia.
Qed.
Fixpoint ifix(f:ienv->ienv)(n:nat)(J:ienv):option ienv:=match n with O=>None
|S n=>if isub(f J)J then Some J else ifix f n(iwiden J(f J)) end.
Lemma ifix_spec {F} f n J0 J:ifix f n J0=Some J ->isub(f J)J=true /\forall s:state 64 F,iok J0 s ->iok J s.
Proof.
revert J0;induction n as[|n IH];intros J0 E;cbn in E;[discriminate E|].
destruct(isub(f J0)J0)eqn:Sb;[injection E as <-;split;[exact Sb|auto]|].
destruct(IH _ E)as(C & M);split;[exact C|intros s O;apply M,iok_widen,O].
Qed.
Lemma ifix_closed f n J:isub(f J)J=true ->ifix f(S n)J=Some J.
Proof. intro C;cbn;rewrite C;reflexivity. Qed.
Section PostDef.
Variable rl:list(varname*varname).
Fixpoint post(p:prog 64)(ie:ienv){struct p}:ienv:=match p with
| Assign Local x e=>iassign ie rl x e
| Seq a b=>ijoin(post a ie)(post b(post a ie))
| Dec y _ e b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(iassign ie rl y e))
| If _ a b=>ijoin(post a ie)(post b ie)
| While g b=>match ifix(fun J0=>post b(refT rl g J0))8 ie with Some J1=>J1 |None=>ikeep(fun k=>keeps_local k p)ie end
| DecCall y _ _ _ b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(ikill y ie))
| _=>ikeep(fun k=>keeps_local k p)ie end.
Definition rlkeep(p:prog 64):bool:=forallb(fun xy=>keeps_local(fst xy)p && keeps_local(snd xy)p && nobind(fst xy)p && nobind(snd xy)p)rl.
End PostDef.
Lemma rlkeep_sub_seq rl a b:rlkeep rl(Seq a b)=true ->rlkeep rl a=true /\rlkeep rl b=true.
Proof.
unfold rlkeep;rewrite !forallb_forall;intro H;split;intros xy I;pose proof(H xy I)as P;cbn[keeps_local nobind]in P;
repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
Qed.
Lemma rok_keep {F} rl p(s t:state 64 F) r:rlkeep rl p=true ->rok rl s ->evaluate(p,s)=(r,t) ->normal_end r ->rok rl t.
Proof.
intros K R E N x y wx wy I Lx Ly;unfold rlkeep in K;rewrite forallb_forall in K;pose proof(K(x,y)I)as P;cbn[fst snd]in P.
repeat rewrite andb_true_iff in P;destruct P as(((Kx & Ky) & _) & _).
rewrite(keeps_local_sound x(p,s)Kx r t E N)in Lx;rewrite(keeps_local_sound y(p,s)Ky r t E N)in Ly;exact(R x y wx wy I Lx Ly).
Qed.
Lemma binding_end {F} k sh f args q(s t:state 64 F) r:evaluate(DecCall k sh f args q,s)=(r,t) ->normal_end r ->
exists val u last,child_run(DecCall k sh f args q)s q(set_var k val(set_locals(locals s)u)) /\
evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(clock s=?0) eqn:C;[injection E as <- _;destruct Nr as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r0|] z] eqn:Run;[destruct r0|];
try solve[injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r' last] eqn:Body;injection E as <- <-.
exists v,z,last;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|reflexivity]].
Qed.
Theorem post_sound {F} rl(x:prog 64*state 64 F):forall ie r t,rlkeep rl(fst x)=true ->iok ie(snd x) ->rok rl(snd x) ->
evaluate x=(r,t) ->normal_end r ->iok(post rl(fst x)ie)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros ie r t K O R E N.
assert(Desc:forall q u,child_run p st q u ->forall ie' rr v,rlkeep rl q=true ->iok ie' u ->rok rl u ->evaluate(q,u)=(rr,v) ->normal_end rr ->iok(post rl q ie')v).
{ intros q u Step ie' rr v Kq Oq Rq Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)ie' rr v Kq Oq Rq Ev Nv). }
assert(Dflt:iok(ikeep(fun k=>keeps_local k p)ie)t).
{ apply(iok_filter _ ie st t O);intros k Kk;exact(keeps_local_sound k(p,st)Kk r t E N). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
try exact Dflt.
- (* Dec *) cbn[post].
pose proof E as E0;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Kd:rlkeep rl p=true /\forall xy,In xy rl ->fst xy<>x /\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_ & _) & (N1 & _)) & (N2 & _));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp & Nx).
assert(Oi:iok(iassign ie rl x e)(set_var x val st)).
{ unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
- destruct(aev_sound ie rl st O R e lo hi val A V)as(w & -> & Bw);exact(iok_set x(lo,hi)ie st w O Bw).
- apply(iok_kill x ie st _ O);intros k Nk;apply setv_other;intro Q;exact(Nk(eq_sym Q)). }
assert(Ri:rok rl(set_var x val st)).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na & Nb);cbn in Na,Nb.
rewrite setv_other in La by(intro Q;exact(Na(eq_sym Q)));rewrite setv_other in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ _ Kp Oi Ri B N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+ apply filter_In in I as(I & P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L,FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+ unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
- (* Assign *) destruct vk;[|exact Dflt];cbn[post].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
+ destruct(aev_sound ie rl st O R e lo hi v A V)as(w & -> & Bw);exact(iok_set x(lo,hi)ie st w O Bw).
+ apply(iok_kill x ie st _ O);intros k Nk;apply setv_other;intro Q;exact(Nk(eq_sym Q)).
- (* Seq *) cbn[post];destruct(rlkeep_sub_seq rl p1 p2 K)as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;apply iok_join_l;exact(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L N).
+ apply iok_join_r.
pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L(or_introl eq_refl))as O1.
exact(Desc _ _(seq_right_run _ _ _ _ L)_ _ _ K2 O1(rok_keep rl p1 st u None K1 R L(or_introl eq_refl))E N).
- (* If *) cbn[post].
assert(K12:rlkeep rl p1=true /\rlkeep rl p2=true).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K;split;rewrite forallb_forall;intros xy I;pose proof(K xy I)as P;
cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _).
+ apply iok_join_l;exact(Desc _ _ Step _ _ _(proj1 K12)O R E N).
+ apply iok_join_r;exact(Desc _ _ Step _ _ _(proj2 K12)O R E N).
- (* While *) cbn[post].
destruct(ifix(fun J0=>post rl p(refT rl e J0))8 ie)as[J|]eqn:Fx;[|exact Dflt].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono);pose proof(Mono st O)as OJ.
assert(Kb:rlkeep rl p=true)by(unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;exact P).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact OJ].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
assert(Or:iok(refT rl e J)(dec_clock st))by exact(refT_ok rl e J st w OJ R G Nz).
assert(Rd:rok rl(dec_clock st))by exact R.
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
assert(BodyOk:forall rr,o=rr ->normal_end rr ->iok J u).
{ intros rr -> Nr;exact(iok_sub _ _ u Cl(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ _ Kb Or Rd B Nr)). }
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(BodyOk _ eq_refl(or_intror(or_introl eq_refl)))].
pose proof(BodyOk _ eq_refl(or_intror(or_intror eq_refl)))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))J _ _ K Ou
(rok_keep rl p(dec_clock st)u _ Kb Rd B(or_intror(or_intror eq_refl)))E N)as Fin.
cbn[post]in Fin;rewrite(ifix_closed _ 7 J Cl)in Fin;exact Fin.
+ pose proof(BodyOk _ eq_refl(or_introl eq_refl))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))J _ _ K Ou
(rok_keep rl p(dec_clock st)u _ Kb Rd B(or_introl eq_refl))E N)as Fin.
cbn[post]in Fin;rewrite(ifix_closed _ 7 J Cl)in Fin;exact Fin.
- (* DecCall *) cbn[post].
destruct(binding_end _ _ _ _ _ _ _ _ E N)as(val & u & last & Child & Ev & ->).
assert(Kd:rlkeep rl p=true /\forall xy,In xy rl ->fst xy<>x /\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_ & _) & (N1 & _)) & (N2 & _));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp & Nx).
assert(Oi:iok(ikill x ie)(set_var x val(set_locals(locals st)u))).
{ apply(iok_kill x ie st _ O);intros k Nk;rewrite setv_other by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
assert(Ri:rok rl(set_var x val(set_locals(locals st)u))).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na & Nb);cbn in Na,Nb.
rewrite setv_other in La by(intro Q;exact(Na(eq_sym Q)));rewrite setv_other in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _ Child _ _ _ Kp Oi Ri Ev N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+ apply filter_In in I as(I & P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L;cbn[res_var];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+ unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
Qed.
(* ---------- Intra-activation site tracker with intervals ---------- *)
Definition vsz(se:senv)(e:exp 64):option N:=match e with
| RField _(Var Local x)=>match sget se x with Some(Comb shs)=>if forallb(fun sh=>match sh with One=>true |_=>false end)shs then Some 1 else None |_=>None end
| _=>vsize se e end.
Lemma vsz_sound {F} se(s:state 64 F) e vv n:sok se s ->eval s e=Some vv ->vsz se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[ | |es|i e1| | | | | | | | | | | |];try exact(vsize_sound se s _ vv n So E V).
cbn[vsz]in V;destruct e1 as[ |vk x| | | | | | | | | | | | | |];try discriminate V;destruct vk;try discriminate V.
destruct(sget se x)as[[| shs|nm]|]eqn:G;try discriminate V;destruct(forallb _ shs)eqn:A;[injection V as <-|discriminate V].
destruct(So x _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E.
destruct w as[wv|vs|nm fs];cbn in Sw;try discriminate Sw;injection Sw as Sw.
destruct(i<?LENGTH vs)eqn:Li;[injection E as <-|discriminate E];apply N.ltb_lt in Li.
assert(Iv:In(EL i vs)vs).
{ assert(LL:forall l:list(panSem.v 64),LENGTH l=N.of_nat(length l))by(clear;induction l as[|a r IH];cbn[LENGTH length];[reflexivity|rewrite IH;lia]).
rewrite EL_nth by exact Li;apply nth_In;rewrite LL in Li;lia. }
rewrite forallb_forall in A;pose proof(A(shape_of(EL i vs)))as P.
rewrite <-Sw in P;specialize(P(in_map _ _ _ Iv)).
destruct(EL i vs)as[wv| |];cbn in P;try discriminate P;reflexivity.
Qed.
Section Track.
Variable rl:list(varname*varname).
Variable stat:renv.
Definition ipat2(e:exp 64):option(varname*exp 64*word 64):=match e with
| Op asm.Add[Var Local b;Panop Mul[E;Const k]]=>Some(b,E,k) |_=>None end.
Lemma ipat2_sound e b E k:ipat2 e=Some(b,E,k) ->e=Op asm.Add[Var Local b;Panop Mul[E;Const k]].
Proof. unfold ipat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
Definition gpat2(e:exp 64):option(varname*exp 64*word 64):=match e with
| Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(g,E,k) |_=>None end.
Lemma gpat2_sound e g E k:gpat2 e=Some(g,E,k) ->e=Op asm.Add[Var Global g;Panop Mul[E;Const k]].
Proof. unfold gpat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
(* Indexed stores: a local base with a room, or a static global base with its static room. *)
Definition iptr(env:renv)(ie:ienv)(e:exp 64)(n:N):bool:=match ipat2 e with
| Some(b,E,k)=>match aev ie rl E with Some(_,h)=>cmem b(h*w2n k+n)env |None=>ptr_ok env e n end
| None=>match gpat2 e with
| Some(g,E,k)=>match aev ie rl E,aget stat g with Some(_,h),Some r=>(h*w2n k+n<=?r) |_,_=>ptr_ok env e n end
| None=>ptr_ok env e n end end.
Lemma iptr_sound {F} H env ie(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->rok rl s ->iptr env ie e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(ptr_sound H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_sound H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(ptr_sound H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(gpat2_sound e g E0 k Gp)as ->.
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(aget_in _ _ _ Ag)Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_sound H env s _ n a Hd O P E)].
pose proof(ipat2_sound e b E0 k Ip)as ->.
destruct(cmem_in _ _ _ P)as(r & Ir & Le).
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Fixpoint itrk(se:senv)(env:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>rlkeep rl a && itrk se env ie a && itrk se(ck(fun k=>keeps_local k a)env)(post rl a ie)b
| If g a b=>itrk se env(refT rl g ie)a && itrk se env(refF g ie)b
| While g b=>rlkeep rl b && match ifix(fun J0=>post rl b(refT rl g J0))8 ie with
| Some J=>itrk se(ck(fun k=>keeps_local k b)env)(refT rl g J)b |None=>false end
| Dec y sh e b=>itrk((y,sh)::se)(decenv stat y e env)(iassign ie rl y e)b
| DecCall y sh _ _ b=>itrk((y,sh)::se)(ck(neqv y)env)(ikill y ie)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>itrk(srem key se)(ck(neqv key)env)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsz se dv with Some n=>iptr env ie de(8*n) |None=>false end end
| StoreByte de _=>iptr env ie de 1
| _=>true end.
Section TA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis Hd:H<dimword 64.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis RK:forall p(s:state 64 F),lreach b e p s ->rok rl s.
Lemma iassign_ok(s:state 64 F) x e0 val ie:iok ie s ->rok rl s ->eval s e0=Some val ->iok(iassign ie rl x e0)(set_var x val s).
Proof.
intros O R V;unfold iassign;destruct(aev ie rl e0)as[[lo hi]|]eqn:A.
- destruct(aev_sound ie rl s O R e0 lo hi val A V)as(w & -> & Bw);exact(iok_set x(lo,hi)ie s w O Bw).
- apply(iok_kill x ie s _ O);intros k Nk;apply setv_other;intro Q;exact(Nk(eq_sym Q)).
Qed.
Lemma itrk_step se env ie p(s:state 64 F) q u:lreach b e p s ->itrk se env ie p=true ->okH H env s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ie',itrk se' env' ie' q=true /\okH H env' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(RK _ _ At)as R.
destruct L;cbn[itrk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(iassign ie rl x e0);split;[exact A|split;[|split]].
+ exact(decenv_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env s x e0 val Hd O(HG _ _ At)H0).
+ exact(iassign_ok s x e0 val ie Oi R H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ie;split;[tauto|split;[|split];assumption].
- destruct A as((Ka & _) & Ab);exists se,(ck(fun k=>keeps_local k p)env),(post rl p ie);split;[exact Ab|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound rl(p,s)ie None u Ka Oi R H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,(refT rl g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_true_iff in Z;exact(refT_ok rl g ie s w Oi R H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,(refF g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Oi H0).
- destruct A as(Kb & A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(refT rl g J);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ lazymatch goal with G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s)) end.
+ intros x sh G;exact(So x sh G).
- destruct A as(Kb & A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),J;split;[cbn[itrk];rewrite Kb,(ifix_closed _ 7 J Cl),ck_idem;exact A|split;[|split]];
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound rl(p,dec_clock s)(refT rl g J)r u Kb _ R Ev NE));exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- exists(srem key se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Oi);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- exists((key,sh)::se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Oi);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exact(sok_cons se _ key sh val So' H2).
Qed.
Theorem itrk_sound se env ie q(u:state 64 F):itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ie',itrk se' env' ie' q=true /\okH H env' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ie;auto|].
destruct IH as(se' & env' & ie' & A' & O' & Oi' & S');exact(itrk_step se' env' ie' p s q u R A' O' Oi' S' L).
Qed.
Theorem itrk_store se env ie de dv(s:state 64 F) dst v:itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->
lreach b e(panLang.Store de dv)s ->ev_offset de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A O Oi So R K D V;destruct(itrk_sound se env ie _ s A O Oi So R)as(se' & env' & ie' & A' & O' & Oi' & S').
cbn[itrk]in A';rewrite K in A';destruct(vsz se' dv)as[n|]eqn:Vs;[|discriminate A'].
rewrite(vsz_sound se' s dv v n S' V Vs);exact(iptr_sound H env' ie' s de(8*n)dst Hd O'(HG _ _ R)Oi'(RK _ _ R)A' D).
Qed.
End TA.
End Track.
End Qz125a.

Module Qz125b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* divmnu footprint: every raw store of its activation ends at or below H, under explicit entry premises. *)
Definition dv_body:=function_body guestFn_divmnu.
Definition dv_ps:=params(strlit "divmnu").
Definition dv_rl:=[(strlit "m",strlit "n")].
Definition dv_env:renv:=[(strlit "q",128);(strlit "r",64)].
Definition dv_ie:ienv:=[(strlit "m",(1,16));(strlit "n",(1,8))].
Example dv_checked:itrk dv_rl statT dv_ps dv_env dv_ie dv_body=true /\
(keeps_local(strlit "m")dv_body && nobind(strlit "m")dv_body && keeps_local(strlit "n")dv_body && nobind(strlit "n")dv_body)=true /\
root_keeps dv_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem divmnu_stores {F}(e s:state 64 F) H de dv dst v:code e=guest_table ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
lreach dv_body e(panLang.Store de dv)s ->ev_offset de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So G Rs K D V.
destruct dv_checked as(A & Kmn & Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km & Nm) & Kn) & Nn).
assert(HG:forall p(x:state 64 F),lreach dv_body e p x ->okG H statT x).
{ intros p x Rx;exact(okG_reached H dv_body e C Rk G p x(lreach_reached _ _ _ _ Rx)). }
assert(RK:forall p(x:state 64 F),lreach dv_body e p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as <- <-.
rewrite(lreach_lkeep _ _ e p x(proj2(andb_true_iff _ _)(conj Km Nm))Rx)in La.
rewrite(lreach_lkeep _ _ e p x(proj2(andb_true_iff _ _)(conj Kn Nn))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
exact(itrk_store dv_rl statT H dv_body e Hd HG RK dv_ps dv_env dv_ie de dv s dst v A O Oi So Rs K D V).
Qed.
End Qz125b.

Module Qz125c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Store-free callee closures ---------- *)
Fixpoint subs(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>subs b
| Seq a b|If _ a b=>subs a++subs b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>subs h
| _=>[] end.
Lemma subs_refl p:In p(subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma subs_trans:forall p q r,In q(subs p) ->In r(subs q) ->In r(subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma lchild_sub {F} p(s:state 64 F) q u:lchild p s q u ->In q(subs p).
Proof.
destruct 1;cbn[subs];try(right;apply subs_refl);try(right;apply in_app_iff;left;apply subs_refl);try(right;apply in_app_iff;right;apply subs_refl).
- destruct(negb _);right;apply in_app_iff;[left|right];apply subs_refl.
- left;reflexivity.
Qed.
Lemma lreach_sub {F} root(e:state 64 F) q u:lreach root e q u ->In q(subs root).
Proof. induction 1 as[|p s q u R IH L];[apply subs_refl|exact(subs_trans _ _ _ IH(lchild_sub _ _ _ _ L))]. Qed.
Fixpoint callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>callees b
| Seq a b|If _ a b=>callees a++callees b
| DecCall _ _ g _ b=>g::callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h |_=>[] end
| _=>[] end.
Lemma calls_callees:forall p q f args,In q(subs p) ->calls_here q f args ->In f(callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[subs]in Iq;cbn[callees];destruct Iq as[<-|Iq];
try(cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];left;reflexivity);
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition bodyof(f:funname):prog 64:=match FLOOKUP guest_table f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Lemma entry_body {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->b=bodyof f.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold bodyof.
destruct(FLOOKUP guest_table f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_ && _)%bool;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
Section Closure.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:list funname).
Hypothesis Cs:code start=guest_table.
Hypothesis Croot:forall f,In f(callees root) ->In f C.
Hypothesis Cclosed:forall g f,In g C ->In f(callees(bodyof g)) ->In f C.
Theorem reached_closure q(u:state 64 F):reached root start q u ->lreach root start q u \/exists g,In g C /\In q(subs(bodyof g)).
Proof.
induction 1 as[|p s q u R IH Step];[left;apply lr0|].
pose proof(path_code _ _ Cs _ _ R)as Cp.
destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
- destruct IH as[A|(g & Ig & Iq)];[left;exact(lrs _ _ _ _ _ _ A L)|right;exists g;split;[exact Ig|exact(subs_trans _ _ _ Iq(lchild_sub _ _ _ _ L))]].
- right;exists f;rewrite(entry_body s f args q ls rt Cp En);split;[|apply subs_refl].
destruct IH as[A|(g & Ig & Ip)].
+ exact(Croot f(calls_callees _ _ f args(lreach_sub _ _ _ _ A)Here)).
+ exact(Cclosed g f Ig(calls_callees _ _ f args Ip Here)).
Qed.
End Closure.
Definition nostore(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false |_=>true end.
(* divmnu's callees are the store-free leaves nlz32 and div64by32. *)
Definition dvC:=[strlit "nlz32";strlit "div64by32"].
Example dvC_ok:forallb(fun f=>memb f dvC)(callees dv_body)=true /\
forallb(fun g=>forallb(fun f=>memb f dvC)(callees(bodyof g)))dvC=true /\
forallb(fun g=>forallb nostore(subs(bodyof g)))dvC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Call-level footprint: every raw store reached during a divmnu call ends at or below H. *)
Theorem divmnu_call_stores {G}(e s:state 64 G) H de dv dst v:code e=guest_table ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
reached dv_body e(panLang.Store de dv)s ->ev_offset de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So Gk Rs K D V.
destruct dvC_ok as(A1 & A2 & A3).
destruct(reached_closure dv_body e dvC C
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>memb_in f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))_ _ Rs)as[L|(g & Ig & Iq)].
- exact(divmnu_stores e s H de dv dst v C Hd O Oi R So Gk L K D V).
- exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
Qed.
End Qz125c.

Module Qz125d.
Import alist.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qz336 Qz2c0 Qz342 Qzc15.
Import Qzb6e Qz72e Qz8ea Qzb7c Qzb73.
Import Qz1050 Qz1051 Qz887 Qz5ee Qzb6a Qzb6b Qzb6c Qz405 Qz318.
Import Qzc4a Qzc8 Qzd2 Qzc4b Qz507 Qz8e4.
Import Qzc4f Qz395 Qzde Qzd7 Qzdb.
Import Qze4 Qz38c Qze3 Qzb4 Qze2 Qze1 Qz396 Qze0 Qzdd Qzc4 Qzb5 Qzc50 Qz9c Qz9d.
Import Qzc5e Qzc60 Qzc5c Qzc51 Qzc2a Qzc18 Qzf Qz1d5 Qza0 Qzbc Qzc7.
Import Qzc66 Qzc69 Qzc6e Qzd0 Qzb0.
Import Qzc64 Qzb3 Qzc2 Qz8e Qz197 Qz392 Qzb1.
Import Qzad Qz171 Qzea Qzac Qzae Qzb2 Qzc65 Qzc52 Qz1f Qz22 Qz8a Qzc1 Qzdf Qz99.
Import Qz397 Qzc48 Qzd3 Qz3c6 Qz8f0 Qz44f Qz434 Qzc16 Qzc49 Qzb48.
Import Qzc57 Qz9c3 Qzc74 Qzc56 Qz9be Qz9c1 Qz9c2 Qzc29 Qzaf Qz9b Qzd Qzb Qz1e Qz8e9 Qz257 Qzc78.

Import Qzc76 Qzc55 Qz8af Qzc53 Qz432 Qz1a0 Qz96.
Import Qzc4c Qzc5a Qzc5b Qzc61 Qzc6f Qzc70 Qzc71 Qzc54 Qzc79 Qzc75 Qzc77 Qz1053.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

(* Companion facts for the witness decoder: cached lengths and node edges, synchronized with the graph induction. *)
Theorem decoded_leaf_cache {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qzc8.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & Stored2 & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
Qed.
Definition decoded_extras {F}(s:state 64 F)(live:word 64->Prop) kinds:=
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
(* Words below the old heap pointer are unchanged: the extras of the old nodes persist. *)
Lemma decoded_extras_old {F}(s t:state 64 F) hp live kinds:trie_blocks(w2n hp)live kinds ->decoded_extras s live kinds ->
old_heap_words s t hp ->decoded_extras t live kinds.
Proof.
intros Blocks (Cache & Edges) Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
split.
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Field by(first[exact I|rewrite K;cbn[trie_block_bytes];lia]);exact E.
+ intros i B;unfold slot_at,slot_address;rewrite Field by(first[exact I|rewrite K;cbn[trie_block_bytes];lia]);exact(E i B).
Qed.
(* Extending the live set by a fresh node whose own extras hold. *)
Lemma decoded_extras_extend {F}(s:state 64 F) live kinds base k:decoded_extras s live kinds ->~live base ->
aligned 3 base ->ordinaryDomain(base+n2w 16)%w ->w2n(theWord(memory s(base+n2w 16)%w))<=heapEnd ->
match k with hashed_block=>True|extension_block=>theWord(memory s(base+n2w 48)%w)<>base
|branch_block=>forall i,i<16 ->slot_at(memory s)base i<>base|leaf_block=>True end ->
decoded_extras s(fun n=>live n \/n=base)(extended_kind kinds base k).
Proof.
intros(Cache & Edges) Fresh Al Dom Len Own;split.
- intros n [I| ->];[exact(Cache n I)|exact(conj Al(conj Dom Len))].
- intros n [I| ->].
+ unfold extended_kind;destruct(decide(n=base))as[->|_];[contradiction|exact(Edges n I)].
+ unfold extended_kind;destruct(decide(base=base))as[_|N];[exact Own|contradiction].
Qed.
Lemma fresh_cache_domain(base:word 64):sourceBase<=w2n base ->w2n base+32<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w 16)%w.
Proof.
intros Low High Al;assert(P:w2n(base+n2w 16)%w=w2n base+16)by(apply frame_slot_offset;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+16)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al;reflexivity.
Qed.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.
End Qz125d.

Module Qz125e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.

Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.

Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import alist.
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

Import alignment.
Import finite_map alist.
Import panSem.
Import asm.

Import Base.
Import alignment.
Import Qz8ec Qz8e3 Qz1053 Qz1051 Qz125d Qz44f Qz434 Qzb6a Qzb48 Qzb6e Qz8ea Qz8b4 Qz424 Qz1a0 Qz3c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The memory part of dv_pool as one heap assertion over cells inside live node blocks, so that frame lemmas
   (key conversion, handle store) apply to it at once. *)
Definition node_cells(kinds:word 64->trie_block_kind)(live:word 64->Prop)(a:word 64):Prop:=exists n,live n /\w2n n<=w2n a /\w2n a+8<=w2n n+trie_block_bytes(kinds n).
Definition edges_at(m:word_heap)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(m(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->slot_at m n i<>n|leaf_block=>True end.
Definition dv_memory(hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(trie_graph_assertion kinds live)m /\holds(disjoint_values hp kinds live)m /\
holds(indexed_cache_nodes live)m /\edges_at m kinds live /\(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n hp)|}.
intros m m' Same(G & V & C & E & B).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
rewrite P;lia. }
split;[|split;[|split;[|split;[|exact B]]]].
- apply(holds_local _ m m');[|exact G];intros a(n & In & Edge).
pose proof(B n In);pose proof(w2n_lt hp);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Same;exists n;split;[exact In|lia].
- apply(holds_local _ m m');[|exact V];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & In & -> & Fit & _);exact(Field n off In Fit).
- apply(holds_local _ m m');[|exact C];intros a(n & In & ->);apply Field;[exact In|pose proof(trie_minimum_block(kinds n));lia].
- intros n In;pose proof(E n In)as En;destruct(kinds n)eqn:K;try exact En.
+ rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact En.
+ intros i I;unfold slot_at,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact(En i I).
Defined.

Lemma dv_pool_memory {F}(s:state 64 F) hp live kinds:dv_pool s hp live kinds <->
heap_ptr_at s hp /\trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\holds(dv_memory hp kinds live)(memory s).
Proof.
split.
- intros(H & B & G & Fl & V & C & E);split;[exact H|split;[exact B|split;[exact Fl|]]].
exact(conj G(conj V(conj C(conj E(proj1 B))))).
- intros(H & B & Fl & G & V & C & E & _);exact(conj H(conj B(conj G(conj Fl(conj V(conj C E)))))).
Qed.
(* Its cells lie in live node blocks: below the heap pointer and above the key workspace. *)
Lemma dv_memory_footprint hp kinds live out:trie_blocks(w2n hp)live kinds ->(forall n,live n ->key_workspace_end out<=w2n n) ->
owned_below(dv_memory hp kinds live)hp /\hash_permissions(dv_memory hp kinds live)sponge_state_address sponge_pad_address out.
Proof.
intros(Fit & _) Above.
assert(Range:forall a,cells(dv_memory hp kinds live)a ->key_workspace_end out<=w2n a /\w2n a+8<=w2n hp).
{ intros a(n & In & L & U);specialize(Fit n In);specialize(Above n In);lia. }
split;[intros a R;exact(proj2(Range a R))|apply above_key_workspace;intros a R;exact(proj1(Range a R))].
Qed.
(* Handle cells [h,h+16) avoid every nonempty value footprint. *)
Definition handle_values_apart(m:word_heap)(h:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=
forall n off,live n ->trie_value_offset(kinds n)=Some off ->
(n2w 0<+theWord(m(n+n2w(off+8))%w))%w=true ->
value_end(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))<=w2n h \/w2n h+16<=w2n(byte_align(theWord(m(n+n2w off)%w))).
Definition witness_memory(h hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(dv_memory hp kinds live)m /\handle_values_apart m h kinds live|}.
intros m m' Same(D & A);split;[exact(holds_local(dv_memory hp kinds live)m m' Same D)|].
destruct D as(_ & _ & _ & _ & B).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
rewrite P;lia. }
intros n off In Key;assert(Fit:off+16<=trie_block_bytes(kinds n))by(destruct(kinds n);cbn[trie_value_offset trie_block_bytes]in Key|-*;try discriminate;injection Key as <-;lia).
rewrite !Field by(first[exact In|lia]);exact(A n off In Key).
Defined.
Lemma witness_memory_raise h hp hp' kinds live m:w2n hp<=w2n hp' ->holds(witness_memory h hp kinds live)m ->holds(witness_memory h hp' kinds live)m.
Proof.
intros G((Gr & V & C & E & B) & A);split;[|exact A].
split;[exact Gr|split;[exact(dv_raise hp hp' kinds live m G V)|split;[exact C|split;[exact E|intros n In;pose proof(B n In);lia]]]].
Qed.




(* Key binding: the nibble-key conversion writes only the key workspace and fresh heap. *)


(* The replacement state before the final handle store, and the store itself. *)
Definition witness_returned_root {F}(s:state 64 F) h root:=exists hp out sec live kinds,
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=Word sec /\live_child live root.






(* The setter spine: key binding, the update arm (supplied per arm), and the final handle publication. *)
End Qz125e.

Module Qz125f.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.

Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0.
Import Qz258 Qz8b6.

Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import Qz8ec Qz8e3 Qz1053 Qz1051 Qz44f Qz434 Qzb6a Qzb48 Qzb6e Qz8ea Qz8b4 Qz424 Qz1a0 Qz3c6.
Import Qz125e Qz889 Qz309 Qz1ee Qz125d Qz318 Qzb0 Qzc4b Qz209.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma fresh_word_domain(base:word 64) o:sourceBase<=w2n base ->o mod 8=0 ->w2n base+o+8<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w o)%w.
Proof.
intros Low Om High Al;assert(P:w2n(base+n2w o)%w=w2n base+o)by(apply frame_slot_offset;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al,Om;reflexivity.
Qed.
(* A setter value (ptr,len) that may be stored into a new leaf: a disjoint_values footprint against the live nodes,
   clear of the handle cells. *)
Definition setter_value(hp h:word 64) kinds (live:word 64->Prop)(ptr len:word 64):Prop:=
dv_range hp kinds live ptr len /\((n2w 0<+len)%w=true ->value_end ptr len<=w2n h \/w2n h+16<=w2n(byte_align ptr)).
(* The witness state inside a setter: witness_returned_root without the root, plus the value being stored. *)


(* node_new_leaf in a witness setter: the fresh leaf (null cache, the setter value) joins the pool. *)
End Qz125f.

Module Qz1260.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz8eb Qz8e6 Qz8e9 Qz8ea.
Import Qz8ec.
Import Qz923 Qz924 Qz921.
Import alignment.
Import Qz91d Qz91e Qz8aa Qz893.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Import Qz125e Qz125f Qz1053 Qz91e Qz91d Qz924 Qz921 Qz893 Qz891 Qz1a0.
(* The witness setter graph with its key paths: every path block's slice is a nibble slice below hp, disjoint
   from the live blocks, and above the key workspace. *)
Definition witness_path_graph_at {F}(s:state 64 F)(h hp out root sec:word 64) live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\holds(trie_handle h root sec)(memory s) /\live_child live root /\
separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(key_workspace_end out)live kinds.
Definition witness_path_graph {F}(s:state 64 F)(h:word 64):=exists hp out root sec live kinds,witness_path_graph_at s h hp out root sec live kinds.


(* After the key conversion: the graph and its paths at the new heap pointer, and the fresh key buffer. *)
End Qz1260.

Module Qz1261.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1260 Qz125e Qz3c6 Qz8b1 Qz8aa Qz91d Qz923 Qz91e Qz1051 Qzb0 Qz8e9 Qz96 Qz1a0 Qz1053 Qz8b4.
Open Scope N_scope.

Definition witness_path_cells {F}(s:state 64 F) live kinds : footprint:=fun a=>
exists n key len,live n /\path_block(kinds n) /\memory s(n+n2w 32)%w=panSem.Word key /\
memory s(n+n2w 40)%w=panSem.Word len /\nibble_cells key(w2n len)a.

Theorem witness_paths_frame_writes {F}(s t:state 64 F) h hp next out root sec live kinds p r writes:
witness_path_graph_at s h hp out root sec live kinds ->heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->writes_within writes(memory s)(memory t) ->
disjoint_cells(cells(witness_memory h hp kinds live))writes ->
disjoint_cells(cells(trie_handle h root sec))writes ->
disjoint_cells(witness_path_cells s live kinds)writes ->
witness_path_graph_at t h next out root sec live kinds.
Proof.
intros(Hp & Hash & Size & Low & Above & Apart & Blocks & Floor & Mem & Handle & Child & Paths & Keys)
Next Growth HashSlot Run Changed Nodes Header Slices.
assert(Field:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Changed;intro Hit;refine(Nodes (n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Next|split;[now rewrite HashSlot|split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[destruct Blocks as(Fit & Distinct);split;[intros n In;specialize(Fit n In);lia|exact Distinct]|split;[exact Floor|]].
split;[apply(witness_memory_raise h hp next _ _ _ Growth);exact(heap_frame _ _ _ _ Changed Nodes Mem)|].
split;[exact(heap_frame _ _ _ _ Changed Header Handle)|split;[exact Child|]].
split.
- intros n In Kind;destruct(Paths n In Kind)as(key & len & P & L & Slice & Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Zero|Bytes];[now left|right].
assert(Protected:disjoint_cells(nibble_cells key(w2n len))writes).
{ intros a A Hit;refine(Slices a _ Hit);exists n,key,len;auto. }
destruct(frame_key_slice s t p r key len _ writes Run Bytes Changed Protected)as(Fit & Nibs);split;[lia|exact Nibs].
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;
rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qz1261.

Module Qz1262.
Import Base.
Import words.
Import panSem.
Import Qz1261 Qz1260 Qz125e Qz3c6 Qz8b1 Qz8aa Qz91d Qz923 Qz91e Qz1051 Qzb0 Qz8e9 Qz96 Qz1a0 Qz1053 Qz8b4.

Open Scope N_scope.

Definition replay_buffer_away {F}(s:state 64 F) h hp root sec live kinds (writes:footprint):=
disjoint_cells(cells(witness_memory h hp kinds live))writes /\
disjoint_cells(cells(trie_handle h root sec))writes /\disjoint_cells(witness_path_cells s live kinds)writes.

Lemma fresh_replay_buffer_away {F}(s:state 64 F) h hp out root sec live kinds writes:
witness_path_graph_at s h hp out root sec live kinds ->
(forall a,writes a ->w2n hp<=w2n a) ->
replay_buffer_away s h hp root sec live kinds writes.
Proof.
intros(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Paths & _) Fresh.
destruct(dv_memory_footprint hp kinds live out Blocks Above)as(Nodes & _).
destruct(setter_handle_footprint h root sec hp out Room Low)as(Handle & _).
split;[intros a Cell Write;specialize(Nodes a Cell);specialize(Fresh a Write);lia|split].
- intros a Cell Write;specialize(Handle a Cell);specialize(Fresh a Write);lia.
- intros a(n & k & l & In & Pb & K & L & Cell) Write.
destruct(Paths n In Pb)as(key & len & P & Size & Slice & _).
rewrite K in P;injection P as <-;rewrite L in Size;injection Size as <-.
destruct Slice as[->|(Fit & _)].
+ destruct Cell as(i & Bound & _);change(i<0)in Bound;lia.
+ pose proof(nibble_cells_below k l (w2n hp)a Fit(w2n_lt hp)Cell);specialize(Fresh a Write);lia.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import Ast.
Import Qz9b Qzf Qzd Qz1dd Qzb.

Theorem returning_replay_buffer {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")bytes ->
witness_path_graph_at s h hp out root sec live kinds ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp bytes in
ret=ValWord hp /\w2n hp+w2n bytes<=w2n next /\
witness_path_graph_at t h next out root sec live kinds /\
replay_buffer_away t h next root sec live kinds (fun a=>w2n hp<=w2n a).
Proof.
intros C Lim Narg Graph Run next.
destruct(heap_alloc_return s t bytes ret C Narg Run)as(base & P & Grow & Max & Return & Mem & G).
pose proof(proj1 Graph)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in P;injection P as <-.
specialize(Grow Lim);fold next in Grow,G.
split;[exact Return|split;[exact Grow|split]].
- refine(witness_paths_frame_writes s t h hp next out root sec live kinds _ _ (fun _=>False)
Graph _ ltac:(lia) _ Run _ _ _ _).
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ intros a _;now rewrite Mem.
+ intros a _ Void;exact Void.
+ intros a _ Void;exact Void.
+ intros a _ Void;exact Void.
- destruct(fresh_replay_buffer_away s h hp out root sec live kinds _ Graph(fun a H=>H))as(Nodes & Handle & Slices).
split;[exact Nodes|split;[exact Handle|]].
unfold witness_path_cells in *;now rewrite Mem.
Qed.
End Qz1262.

Module Qz1263.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1260 Qz125e Qz3c6 Qz8b1 Qz8aa Qz91d Qz923 Qz91e Qz1051 Qzb0 Qz8e9 Qz96 Qz1a0 Qz1053 Qz8b4.
Open Scope N_scope.

Import Ast.
Import Qzf Qzd Qzb Qz1dd.
Import words alignment.
Import Qz924 Qz1261 Qz1262 Qz9b.
Lemma allocated_window_away {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->has_word s(strlit "n")bytes ->
witness_path_graph_at s h hp out root sec live kinds ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
replay_buffer_away t h (heap_next hp bytes) root sec live kinds (fun a=>w2n hp<w2n a+8).
Proof.
intros C Lim Al Narg Graph Run.
destruct(heap_alloc_return s t bytes ret C Narg Run)as(base & P & Grow & Max & Return & Mem & G).
pose proof Graph as(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Paths & _).
destruct(dv_memory_footprint hp kinds live out Blocks Above)as(Nodes & _).
destruct(setter_handle_footprint h root sec hp out Room Low)as(Handle & _).
split;[intros a A Bad;specialize(Nodes a A);lia|split].
- intros a A Bad;specialize(Handle a A);lia.
- intros a(n & key & len & In & Kind & K & L & Cell)Bad;rewrite Mem in K,L.
destruct(Paths n In Kind)as(k & l & Pk & Pl & V & _).
rewrite K in Pk;injection Pk as <-;rewrite L in Pl;injection Pl as <-.
destruct V as[->|Slice].
+ destruct Cell as(i & Bound & _);change(i<0)in Bound;lia.
+ pose proof(nibble_word_extent key len hp a Al(proj1 Slice)Cell);lia.
Qed.
End Qz1263.

Module Qz1264.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Definition g1W:=map strlit["divmnu";"memzero";"memcpy";"st_be64";"st_be32";"u256_to_be32";"buffer_read";"keccak256";"alloc";"heap_mark";"heap_release";"charge_gas"].
Definition isW1 f:=memb f g1W.
Definition cn(e:exp 64):option N:=option_map(fun w=>w2n w)(cval e).
Definition wreq1(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "memzero") then match args with [d;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "memcpy") then match args with [d;_;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "st_be64") then match args with [d;_]=>Some[(d,8)] |_=>None end
else if bool_decide(f=strlit "st_be32") then match args with [d;_]=>Some[(d,4)] |_=>None end
else if bool_decide(f=strlit "u256_to_be32") then match args with [_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "buffer_read") then match args with [_;_;_;n;d]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "keccak256") then match args with [_;_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "divmnu") then match args with [q;r;_;_;_;_]=>Some[(q,128);(r,64)] |_=>None end
else if memb f(map strlit["alloc";"heap_mark";"heap_release";"charge_gas"]) then Some[] else None.






(* Representative precompile: pre_bls_g1_add with its nested point helpers g1_ and field helpers bls_fp_.
   Explicit span contracts (g1spec): exec out 128, encode out 128, decode/add/double/set_inf/copy r 144, normalize r 96,
   fp encode64 out 64, fp to_be48 / decode64 out 48. Summarized calls (g1W) carry destination requirements (wreq1). *)






Definition g1_body:=function_body guestFn_pre_bls_g1_add.
Section G1.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached g1_body start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






(* Every reached site of the pre_bls_g1_add run is in a checked activation or inside a summarized call. *)


(* RawRes for the checked activations: every raw (non-ev-slot) store misses the protected frame cells. *)




(* Destination requirements at every reached summarized call (memzero/memcpy/st_be64 ... spans below H). *)


End G1.
End Qz1264.

Module Qz1265.
Import Base Classical.
Import words.
Import finite_map alist.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1264 Qz1257 Qz1d0 Qzf Qzd Qz1038 Qzb Qz1d6 Qz255 Qz98b Qz7a0 Qz502.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma checked_scalar_call_argument {F}(s:state 64 F) f args body ls rt
parameters expected expected_rt i key expr:
code s=guest_table ->entry_call s f args body ls rt ->
FLOOKUP guest_table f=Some(parameters,(expected,expected_rt)) ->
nth_error parameters i=Some(key,One) ->nth_error args i=Some expr ->
exists w,body=expected /\eval s expr=Some(ValWord w) /\
has_word(set_locals ls(dec_clock s))key w.
Proof.
intros Code (vs & Values & Lookup & _) Declaration Param Operand.
unfold lookup_code in Lookup;rewrite Code,Declaration in Lookup.
lazymatch type of Lookup with (if ?check then _ else _)=_ =>
destruct check eqn:Shape in Lookup
end;[injection Lookup as <- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(Distinct & Types).
apply ALL_DISTINCT_NoDup_list in Distinct;apply bool_decide_spec in Types.
destruct(mmap_nth (eval s) args vs i expr Values Operand)as(value & At & Read).
pose proof(rel_nth _ _ _ _ _ Types Param At)as Kind.
destruct(shaped_one value (eq_sym Kind))as(w & ->).
exists w;split;[reflexivity|split;[exact Read|]].
unfold has_word;cbn[set_locals locals].
assert(Width:length(List.map fst parameters)=length vs)by(rewrite length_map;exact(rel_len _ _ Types)).
assert(Name:nth_error(List.map fst parameters)i=Some key)by(rewrite nth_error_map,Param;reflexivity).
rewrite(zip_nth _ _ _ _ _ Distinct Width Name);exact At.
Qed.

Local Lemma constant_copy_size {F}(s:state 64 F)e k:
cn e=Some k ->eval s e=Some(ValWord(n2w k)).
Proof.
unfold cn;destruct(cval e)as[value|]eqn:Compute;cbn[option_map];[|discriminate].
intro Eq;injection Eq as <-.
rewrite n2w_w2n;exact(cval_sound s e value Compute).
Qed.

Local Definition clear_parameters:=[(strlit "dst",One);(strlit "n",One)].
Local Definition copy_parameters:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example checked_clear_decl:
FLOOKUP guest_table(strlit "memzero")=Some(clear_parameters,(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example checked_copy_decl:
FLOOKUP guest_table(strlit "memcpy")=Some(copy_parameters,(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem checked_memzero_stores {F}(s:state 64 F) args body ls rt H rs:
code s=guest_table ->entry_call s(strlit "memzero")args body ls rt ->
wreq1(strlit "memzero")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->table_writes_separate body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|size[|unused more]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_clear_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt _
_ _ 1%nat(strlit "n")size Code Enter checked_clear_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
pose proof(constant_copy_size s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(memzero_reached_writes _ base n a Base Count ltac:(lia) ltac:(lia)).
Qed.

Theorem checked_memcpy_stores {F}(s:state 64 F) args body ls rt H rs:
code s=guest_table ->entry_call s(strlit "memcpy")args body ls rt ->
wreq1(strlit "memcpy")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->table_writes_separate body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|src[|size[|unused more]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_copy_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt _
_ _ 2%nat(strlit "n")size Code Enter checked_copy_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
pose proof(constant_copy_size s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(memcpy_reached_writes _ base n a Base Count ltac:(lia) ltac:(lia)).
Qed.

Local Definition buffer_read_parameters:=
[(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)].

Local Example checked_buffer_read_decl:
FLOOKUP guest_table(strlit "buffer_read")=
Some(buffer_read_parameters,(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem checked_buffer_read_effect {F}(s t:state 64 F) args body ls rt ret H rs:
code s=guest_table ->entry_call s(strlit "buffer_read")args body ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros Code Enter Dst Fits Narrow Run.
destruct args as[|buf[|len[|start[|size[|dst[|extra more]]]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] body ls rt
_ _ _ 4%nat(strlit "out")dst Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(length & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(offset & _ & _ & Offset).
pose proof(constant_copy_size s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
assert(Width:w2n(n2w n:word 64)=n).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|lia]. }
destruct(buffer_read_range (set_locals ls(dec_clock s)) t base(n2w n)length offset ret
Code Base Count Length Offset ltac:(rewrite Width;lia) ltac:(rewrite Width;lia) Run)
as(Globals & Outside).
split;[exact Globals|].
intros a Above;change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;rewrite Width;lia.
Qed.
End Qz1265.

Module Qz1266.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1260 Qz125e Qz3c6 Qz8b1 Qz8aa Qz91d Qz923 Qz91e Qz1051 Qzb0 Qz8e9 Qz96 Qz1a0 Qz1053 Qz8b4.
Open Scope N_scope.

Import Ast.
Import Qzf Qzd Qzb Qz1dd.
Import words.
Import Qz1262 Qz1261 Qz1260 Qzd5 Qz3d8 Qz3d7 Qz545 Qz91d.

Definition replay_buffer_words base size:footprint:=
fun a=>base<w2n a+8 /\w2n a<base+size.

Theorem replay_buffer_write {F}(s t:state 64 F)h hp out root sec live kinds base size dst len p r:
witness_path_graph_at s h hp out root sec live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words base size) ->
base<=dst ->dst+len<=base+size ->globals t=globals s ->
unchanged_around_bytes s t dst len ->evaluate(p,s)=(r,t) ->
witness_path_graph_at t h hp out root sec live kinds /\
replay_buffer_away t h hp root sec live kinds(replay_buffer_words base size).
Proof.
intros Graph (Nodes & Handle & Slices) Lo Hi Gl Words Run.
assert(Write:writes_within(replay_buffer_words base size)(memory s)(memory t)).
{ intros a Safe;unfold replay_buffer_words in Safe;apply Words;lia. }
assert(Head:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In K off O;apply Write;intro W;refine(Nodes _ _ W);exists n;split;[exact In|].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;
cbn[trie_block_bytes]in Fit|-*;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(witness_paths_frame_writes s t h hp hp out root sec live kinds p r _ Graph _ (N.le_refl _) _ Run Write Nodes Handle Slices).
+ unfold heap_ptr_at;rewrite Gl;exact(proj1 Graph).
+ now rewrite Gl.
- split;[exact Nodes|split;[exact Handle|]].
intros a(n & key & l & In & K & P & L & A)W;refine(Slices a _ W).
rewrite(Head n In K 32(or_introl eq_refl))in P;rewrite(Head n In K 40(or_intror eq_refl))in L.
exists n,key,l;auto.
Qed.
End Qz1266.

Module Qz1267.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1260 Qz125e Qz3c6 Qz8b1 Qz8aa Qz91d Qz923 Qz91e Qz1051 Qzb0 Qz8e9 Qz96 Qz1a0 Qz1053 Qz8b4.
Open Scope N_scope.

Import alignment.
Import SourceSemantics Parameters.
Import Qz125f Qz1262 Qz1263 Qz1261 Qz1266 Qz318 Qz45e Qz13b Qz9b Qz1dd Qzf Qzd Qzb.
Import Ast.
Import Qz327.

Lemma allocated_setter_value {F}(s t:state 64 F)h hp out root sec live kinds bytes val len:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->has_word s(strlit "n")bytes ->
witness_path_graph_at s h hp out root sec live kinds ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return val),t) ->
w2n len<=w2n bytes ->setter_value (heap_next hp bytes) h kinds live hp len.
Proof.
intros C Lim Al Narg Graph Run Size.
destruct(heap_alloc_return s t bytes val C Narg Run)as(base & P & Grow & Max & R & Mem & G).
destruct Graph as(Hp & Hash & Room & Low & Above & _ & Blocks & _).
unfold heap_ptr_at in Hp;rewrite Hp in P;injection P as <-;specialize(Grow Lim).
pose proof(N.le_max_l (w2n sponge_frontier)(w2n out+40))as Floor;fold(key_workspace_end out)in Floor.
assert(Ba:byte_align hp=hp)by(change(align 3 hp=hp);exact(proj1(bool_decide_spec _)Al)).
split.
- split;[assert(w2n heap_limit<=heapEnd)by(vm_compute;discriminate);lia|].
intros Pos;pose proof(positive_length _ Pos)as Nonempty;rewrite Ba;split.
+ apply heap_word_access;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Floor;lia|change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia|exact Al].
+ split;[lia|split].
* apply value_end_le;[lia|]. assert(A:aligned 3(heap_next hp bytes))by(apply aligned_align);apply aligned_w2n in A;exact A.
* intros n In;right;exact(proj1 Blocks n In).
- intros Pos;right;rewrite Ba;lia.
Qed.
End Qz1267.

Module Qz1268.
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
Import Qzb Qz137 Qz125a Qz2ef Qzb1 Qza1 Qzf.

Open Scope N_scope.
Local Opaque evaluate.

Definition account_balance_scan_guard:exp 64:=
Cmp Lower(Var Local(strlit "z"))(Const(n2w 32)).

Definition account_balance_scan_body:prog 64:=
Seq(If(Cmp NotEqual
(LoadByte(Op Add[Var Global(strlit "mpt_hash_scratch");Var Local(strlit "z")]))
(Const(n2w 0)))panLang.Break Skip)
(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)])).

Definition account_balance_scan:=While account_balance_scan_guard account_balance_scan_body.

Local Lemma account_balance_scan_branch {F}(s t:state 64 F) r:
evaluate(account_balance_scan_body,s)=(r,t) ->
(r=Some panSem.Break /\ t=s) \/
evaluate(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)]),s)=(r,t) \/
(r=Some Error /\ t=s).
Proof.
unfold account_balance_scan_body;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)as[[[w]| |]|]end;
try solve[intros[= <- <-];right;right;split;reflexivity].
destruct(negb _).
- rewrite(evaluate_eqn panLang.Break);cbn[evaluate_body];intros[= <- <-];left;split;reflexivity.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];intro Run;right;left;exact Run.
Qed.

Theorem account_balance_scan_returns {F}(s t:state 64 F) z:
z<=32 ->has_word s(strlit "z")(n2w z) ->
evaluate(account_balance_scan,s)=(None,t) ->
exists last,last<=32 /\has_word t(strlit "z")(n2w last) /\memory_globals t=memory_globals s.
Proof.
remember(clock s)as fuel;revert s Heqfuel z.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> z Limit Z Run.
unfold account_balance_scan at 1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s account_balance_scan_guard)as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exists z;auto].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(lower_true s _ _ w Guard Nz)as(left & right & X & Y & Less).
change(eval s(Var Local(strlit "z"))=Some(ValWord(n2w z)))in Z.
rewrite Z in X;injection X as <-.
change(Some(ValWord(n2w 32))=Some(ValWord right))in Y;injection Y as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;lia).
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(account_balance_scan_body,dec_clock s))as[r u]eqn:Step in Run.
destruct(account_balance_scan_branch _ _ _ Step)as[(-> & ->)|[Assign|(-> & ->)]].
- injection Run as <-;exists z;split;[exact Limit|exact(conj Z eq_refl)].
- destruct r as[res|];[destruct res;try discriminate Run|].
all:try solve[rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign;
destruct(eval _ _ )in Assign;try discriminate Assign;destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign].
destruct(assignment_state _ _ _ _ Assign)as(value & Value & ->).
change(has_word(dec_clock s)(strlit "z")(n2w z))in Z.
cbn[eval OPT_MMAP]in Value;rewrite Z in Value.
change(Some(ValWord((n2w z+(n2w 1+n2w 0))%w))=Some value)in Value.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Value;injection Value as <-.
lazymatch type of Run with evaluate(_,?next)=_=>set(u:=next)in * end.
assert(Hnext:has_word u(strlit "z")(n2w(z+1))).
{ unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Time:clock u<clock s)by(unfold u;cbn[set_var set_locals dec_clock set_clock clock];lia).
exact(IH(clock u)Time u eq_refl(z+1)ltac:(lia)Hnext Run).
- discriminate Run.
Qed.

Lemma account_balance_scan_no_return {F}(s t:state 64 F)ret:
evaluate(account_balance_scan,s)<>(Some(panSem.Return ret),t).
Proof.
unfold account_balance_scan.
refine((@while_return_spec F (fun _=>False) account_balance_scan_guard account_balance_scan_body _)s t ret).
intros src dst value Run.
destruct(account_balance_scan_branch _ _ _ Run)as[(Impossible & _)|[Assign|(Impossible & _)]];try discriminate Impossible.
rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign.
destruct(eval _ _)in Assign;try discriminate Assign.
destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign.
Qed.
End Qz1268.

Module Qz1269.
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
Import Qz1e4 Qz2c1 Qz1265 Qzd Qzb Qz8e Qzd5 Qz8a Qzb1 Qz1d0 Qz3d4 Qzf Qz3d8.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition loc x:=Var Local(strlit x):exp 64.

Definition account_field_destination:=Op Add[loc "out";loc "off"].

Definition account_field_advance key:=Assign Local(strlit "off")(Op Add[loc "off";Var Local key]).

Lemma account_local_add {F}(s:state 64 F)x y (a b:word 64):
has_word s x a ->has_word s y b ->
eval s(Op Add[Var Local x;Var Local y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Lemma returning_field_binding {F} key f args tail(s t:state 64 F)ret:
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
evaluate(tail,set_var key value(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\
t=leave_local s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool;[|discriminate].
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
exists b,ls,rt,v,z,last;split;[exists vs;auto|auto].
Qed.

Local Definition word_decl:=[(strlit "dst",One);(strlit "w",One)].
Local Definition string_decl:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example account_field_code:
FLOOKUP guest_table(strlit "rlp_encode_word")=Some(word_decl,(function_body guestFn_rlp_encode_word,One)) /\
FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some(string_decl,(function_body guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;split;reflexivity. Qed.

Definition account_field_effect {F}(s:state 64 F) f args (dst:word 64) (width:N):Prop:=
forall body ls rt ret t,entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists n,1<=n<=width /\ret=ValWord(n2w n) /\writes_in s t (w2n dst)n.

Lemma account_nonce_effect {F}(s:state 64 F) dst src:
code s=guest_table ->eval s account_field_destination=Some(ValWord dst) ->
w2n dst+9<=dimword 64 ->
account_field_effect s(strlit "rlp_encode_word")[account_field_destination;src]dst 9.
Proof.
intros Code Destination Fit body ls rt ret t Enter Run.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_word")[account_field_destination;src]
body ls rt _ _ _ 0%nat(strlit "dst")account_field_destination Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(out & -> & Eval & Out).
rewrite Destination in Eval;injection Eval as <-.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_word")[account_field_destination;src]
_ ls rt _ _ _ 1%nat(strlit "w")src Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(nonce & _ & _ & Nonce).
exact(rlp_word_output_range (set_locals ls(dec_clock s)) t dst nonce ret Code Out Nonce Fit Run).
Qed.

Lemma account_bytes_effect {F}(s:state 64 F) dst src len maxlen:
code s=guest_table ->eval s account_field_destination=Some(ValWord dst) ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=maxlen) ->
maxlen<=55 ->w2n dst+56<=dimword 64 ->
account_field_effect s(strlit "rlp_encode_bytes")[account_field_destination;src;len]dst(1+maxlen).
Proof.
intros Code Destination Length Max Fit body ls rt ret t Enter Run.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_bytes")[account_field_destination;src;len]
body ls rt _ _ _ 0%nat(strlit "dst")account_field_destination Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(out & -> & Eval & Out).
rewrite Destination in Eval;injection Eval as <-.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_bytes")[account_field_destination;src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(count & _ & Count & Size).
pose proof(Length count Count)as Small.
destruct(short_bytes_output (set_locals ls(dec_clock s)) t dst count ret Code Out Size ltac:(lia) Fit Run)
as(n & Width & Value & Globals & Writes).
exists n;split;[lia|exact(conj Value(conj Globals Writes))].
Qed.

Lemma account_field_appended {F}(s t:state 64 F) f args dst out off width key tail ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
key<>strlit "out" ->key<>strlit "off" ->
w2n dst=w2n out+off ->account_field_effect s f args dst width ->
evaluate(DecCall key One f args(Seq(account_field_advance key)tail),s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=width /\code u=guest_table /\
has_word u(strlit "out")out /\has_word u(strlit "off")(n2w(off+n)) /\
(forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) /\
writes_in s u (w2n out) (off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last /\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Destination Effect Run.
destruct(returning_field_binding _ _ _ _ _ _ _ Run)as(body & ls & rt & value & mid & last & Enter & Body & Rest & ->).
destruct(Effect body ls rt value mid Enter Body)as(n & Size & -> & Globals & Writes).
lazymatch type of Rest with evaluate(_,?ready)=_=>set(z:=ready)in * end.
destruct(returning_sequence (account_field_advance key) tail z last ret eq_refl Rest)as(u & Advance & Tail).
destruct(assignment_state _ _ _ _ Advance)as(new & Value & ->).
assert(Old:has_word z(strlit "off")(n2w off)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Width:has_word z key(n2w n)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
change(eval z(Op Add[Var Local(strlit "off");Var Local key])=Some new)in Value.
rewrite(account_local_add z _ _ _ _ Old Width),word_add_n2w in Value;injection Value as <-.
set(u:=set_var(strlit "off")(ValWord(n2w(off+n)))z)in *.
assert(Keep:forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x).
{ intros x A B;unfold u,z;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);congruence. }
exists u,last,n;split;[exact Size|].
split;[unfold u,z;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Code|].
split;[unfold has_word;rewrite Keep;[exact Out|discriminate|congruence]|].
split;[unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Keep|split;[|exact(conj Tail(conj eq_refl eq_refl))]].
split;[exact Globals|].
intros a Around;change(memory mid a=memory s a);apply Writes;rewrite Destination;lia.
Qed.
End Qz1269.

Module Qz126a.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qz1269 Qz1e4 Qzb Qz96 Qzd5 Qzf.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.

Definition account_header_suffix:prog 64:=
Seq(StoreByte(loc "out")(Const(n2w 248)))
(Seq(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))
(panLang.Return(loc "off"))).

Definition account_bytes key src len tail:prog 64:=
DecCall(strlit key)One(strlit "rlp_encode_bytes")[account_field_destination;src;len]
(Seq(account_field_advance(strlit key))tail).

Definition account_code_field:=account_bytes "wc" (loc "code_hash")(Const(n2w 32))account_header_suffix.
Definition account_storage_field:=account_bytes "wsl" (loc "storage_root")(Const(n2w 32))account_code_field.
Definition account_balance_length:=Op Sub[Const(n2w 32);loc "z"].
Definition account_balance_field:=account_bytes "wb"
(Op Add[Var Global(strlit "mpt_hash_scratch");loc "z"])account_balance_length account_storage_field.

Local Lemma resize_account_frame {F}(s t:state 64 F) out n m:
n<=m ->writes_in s t out n ->writes_in s t out m.
Proof. intros Fits(G & W);split;[exact G|intros a Around;apply W;lia]. Qed.

Local Lemma close_account_frame {F}(s u last t:state 64 F)out used:
used<=110 ->writes_in s u out used ->writes_in u last out 110 ->
globals t=globals last ->memory t=memory last ->writes_in s t out 110.
Proof.
intros Fits W Tail Globals Memory.
destruct(writes_in_trans _ _ _ _ _ (resize_account_frame s u _ _ _ Fits W)Tail)as(G & M).
split;[congruence|intros a Around;rewrite Memory;exact(M a Around)].
Qed.

Local Lemma account_header_suffix_writes {F}(s t:state 64 F) out ret:
has_word s(strlit "out")out ->w2n out+110<=dimword 64 ->
evaluate(account_header_suffix,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n out)110.
Proof.
unfold account_header_suffix;intros Out Fit Run.
refine(byte_then_return s t (strlit "out")0 out _ _ _ ret (w2n out)110 eq_refl Out
ltac:(lia)ltac:(lia)_ Run).
intros u U Tail.
refine(byte_then_return u t (strlit "out")1 out _ _ _ ret (w2n out)110 eq_refl U
ltac:(lia)ltac:(lia)_ Tail).
intros z _ End;exact(return_writes_in z t _ ret _ _ End).
Qed.

Local Lemma account_bytes_appended {F}(s t:state 64 F) out off key src len tail ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
strlit key<>strlit "out" ->strlit key<>strlit "off" ->
w2n out+off+56<=dimword 64 ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=32) ->
evaluate(account_bytes key src len tail,s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=33 /\code u=guest_table /\
has_word u(strlit "out")out /\has_word u(strlit "off")(n2w(off+n)) /\
writes_in s u (w2n out)(off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last /\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Room Length Run.
set(dst:=(out+n2w off)%w).
assert(Place:w2n dst=w2n out+off)by(unfold dst;apply frame_slot_offset;lia).
pose proof(account_local_add s _ _ _ _ Out Off)as Dst.
change(eval s account_field_destination=Some(ValWord dst))in Dst.
pose proof(account_bytes_effect s dst src len 32 Code Dst Length ltac:(lia)ltac:(lia))as Effect.
destruct(account_field_appended s t _ _ dst out off 33 _ tail ret Code Out Off KeyOut KeyOff Place Effect Run)
as(u & last & n & Bound & Cu & Ou & Fu & _ & Writes & Tail & G & M).
exists u,last,n;auto 10.
Qed.

Local Lemma account_word32_literal {F}(s:state 64 F)n:
eval s(Const(n2w 32))=Some(ValWord n) ->w2n n<=32.
Proof. intros[= <-];change(32<=32);lia. Qed.

Local Lemma account_balance_length_bound {F}(s:state 64 F) z n:
z<=32 ->has_word s(strlit "z")(n2w z) ->
eval s account_balance_length=Some(ValWord n) ->w2n n<=32.
Proof.
intros Small Z Run;cbn[account_balance_length loc eval OPT_MMAP]in Run;rewrite Z in Run.
change(Some(ValWord((n2w 32-n2w z)%w))=Some(ValWord n))in Run.
pose proof(f_equal (fun v=>match v with Some(Val(Word p))=>p|_=>n2w 0 end)Run)as Equal.
change((n2w 32-n2w z)%w=n)in Equal.
rewrite <-(@n2w_sub 64 32 z Small)in Equal.
rewrite <-Equal.
assert(Fit:32-z<dimword 64)by(change(32-z<18446744073709551616);lia).
assert(Value:w2n(n2w(32-z):word 64)=32-z)by(rewrite w2n_n2w;apply N.mod_small;exact Fit).
rewrite Value;lia.
Qed.

Import Qzc7 Qzd4 Qz953 Qz3d4.
Local Lemma account_header_suffix_length {F}(s t:state 64 F) off ret:
has_word s(strlit "off")(n2w off) ->evaluate(account_header_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w off).
Proof.
intros Off Run.
destruct(seq_return_after (StoreByte(loc "out")(Const(n2w 248))) _ s t ret (fun a b v R=>byte_assign_exit (StoreByte(loc "out")(Const(n2w 248))) eq_refl a b _ R) Run)as(u & First & Rest).
destruct(seq_return_after (StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])) _ u t ret (fun a b v R=>byte_assign_exit (StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])) eq_refl a b _ R) Rest)as(v & Second & End).
assert(V:eval v(loc "off")=Some(ValWord(n2w off))).
2:{ exact(proj1(encoding_return v t _ (n2w off) ret V End)). }
change(has_word v(strlit "off")(n2w off));unfold has_word.
pose proof(keeps_local_sound(strlit "off")((StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])),u) eq_refl None v Second(or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "off")((StoreByte(loc "out")(Const(n2w 248))),s) eq_refl None u First(or_introl eq_refl))as K1;exact(eq_trans K2(eq_trans K1 Off)).
Qed.

Theorem account_string_fields_result {F}(s t:state 64 F) out off z ret:
code s=guest_table ->w2n out+134<=dimword 64 ->
off<=11 ->z<=32 ->has_word s(strlit "z")(n2w z) ->
has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
evaluate(account_balance_field,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n out)110 /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Room Off Z Balance Out Cursor Run.
destruct(account_bytes_appended s t out off "wb" _ _ account_storage_field ret
Code Out Cursor ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun n=>account_balance_length_bound s z n Z Balance)Run)
as(b & tb & nb & NB & Cb & Ob & Fb & Wb & Rb & Gb & Mb).
destruct(account_bytes_appended b tb out (off+nb) "wsl" _ _ account_code_field ret
Cb Ob Fb ltac:(discriminate)ltac:(discriminate)ltac:(lia)(account_word32_literal b)Rb)
as(r & tr & nr & NR & Cr & Or & Fr & Wr & Rr & Gr & Mr).
destruct(account_bytes_appended r tr out (off+nb+nr) "wc" _ _ account_header_suffix ret
Cr Or Fr ltac:(discriminate)ltac:(discriminate)ltac:(lia)(account_word32_literal r)Rr)
as(c & tc & nc & NC & Cc & Oc & Fc & Wc & Rc & Gc & Mc).
split.
2:{ exists(off+nb+nr+nc);split;[lia|exact(account_header_suffix_length c tc _ ret Fc Rc)]. }
refine(close_account_frame s b tb t (w2n out)(off+nb) ltac:(lia)Wb _ Gb Mb).
refine(close_account_frame b r tr tb (w2n out)(off+nb+nr) ltac:(lia)Wr _ Gr Mr).
refine(close_account_frame r c tc tr (w2n out)(off+nb+nr+nc) ltac:(lia)Wc _ Gc Mc).
exact(account_header_suffix_writes c tc out ret Oc ltac:(lia)Rc).
Qed.
End Qz126a.

Module Qz126b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1268 Qz1269 Qz126a Qz1e4 Qz2c1 Qz1265 Qzd Qzb Qzfc9 Qz96 Qzc4 Qz953 Qzd5 Qz1d0 Qzf Qz99 Qzc7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition hash_key:=strlit "mpt_hash_scratch".

Local Definition balance_lane_address off:exp 64:=
if off=?0 then Var Global hash_key else gas_addr hash_key off.
Local Definition balance_lane lane off:prog 64:=
Call(Some(None,None))(strlit "st_be64")[balance_lane_address off;RField lane(loc "balance")].
Local Definition balance_lanes:=[(3,0);(2,8);(1,16);(0,24)].
Local Definition write_balance fields tail:prog 64:=
List.fold_right(fun '(lane,off) rest=>Seq(balance_lane lane off)rest)tail fields.

Local Definition scanned_balance:prog 64:=
Dec(strlit "z")One(Const(n2w 0))(Seq account_balance_scan account_balance_field).

Local Definition account_encoder:prog 64:=
Dec(strlit "off")One(Const(n2w 2))
(DecCall(strlit "w")One(strlit "rlp_encode_word")[account_field_destination;loc "nonce"]
(Seq(account_field_advance(strlit "w"))(write_balance balance_lanes scanned_balance))).

Local Example account_encoder_checked:
function_body guestFn_encode_account=account_encoder.
Proof. vm_compute;reflexivity. Qed.

Local Lemma balance_lane_address_eval {F}(s:state 64 F) hash off:
FLOOKUP(globals s)hash_key=Some(ValWord hash) ->
eval s(balance_lane_address off)=Some(ValWord(hash+n2w off)%w).
Proof.
intro Hash;unfold balance_lane_address;destruct(N.eqb_spec off 0)as[->|Nonzero].
- rewrite(proj1 WORD_ADD_0);exact Hash.
- exact(gas_address_eval s hash_key hash off Hash).
Qed.

Local Example balance_st_be64_decl:
FLOOKUP guest_table(strlit "st_be64")=
Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma balance_lanes_write {F}(s t:state 64 F) fields tail hash ret:
Forall(fun field=>snd field+8<=32)fields ->
code s=guest_table ->FLOOKUP(globals s)hash_key=Some(ValWord hash) ->
w2n hash+32<=dimword 64 ->
evaluate(write_balance fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\locals u=locals s /\writes_in s u (w2n hash)32 /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Layout;revert s;induction Layout as[|[lane off] fields Off Layout IH].
- intros s Code Hash Fit Run;exists s;repeat split;try assumption;intros;reflexivity.
- intros s Code Hash Fit Run;cbn[write_balance List.fold_right balance_lane]in Run;cbn[snd]in Off.
assert(Address:w2n(hash+n2w off)%w=w2n hash+off)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ s t _ _ _ ret (hash+n2w off)%w (w2n hash)32 balance_st_be64_decl Code
(balance_lane_address_eval s hash off Hash)
(fun a b value C H R=>st_be64_writes a b (hash+n2w off)%w value (w2n hash)32 C H
ltac:(lia)ltac:(lia)ltac:(lia)R) Run)as(u & Local & CodeU & Prefix & Rest).
assert(HashU:FLOOKUP(globals u)hash_key=Some(ValWord hash))by(rewrite(proj1 Prefix);exact Hash).
destruct(IH u CodeU HashU Fit Rest)as(next & CodeN & LocalN & Suffix & End).
exists next;split;[exact CodeN|split;[congruence|split;[|exact End]]].
exact(writes_in_trans _ _ _ _ _ Prefix Suffix).
Qed.

Local Lemma scanned_balance_writes {F}(s t:state 64 F) out off ret:
code s=guest_table ->w2n out+134<=dimword 64 ->
off<=11 ->has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
evaluate(scanned_balance,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n out)110 /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Room Off Out Cursor Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value & last & [= <-] & Body & ->).
set(z:=set_var(strlit "z")(ValWord(n2w 0))s)in *.
destruct(seq_return_after account_balance_scan account_balance_field z last ret
account_balance_scan_no_return Body)as(u & Scan & Tail).
assert(Zero:has_word z(strlit "z")(n2w 0)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(account_balance_scan_returns z u 0 ltac:(lia) Zero Scan)as(n & Small & Count & Data).
assert(OutU:has_word u(strlit "out")out).
{ unfold has_word;rewrite(keeps_local_sound(strlit "out")(account_balance_scan,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Out. }
assert(OffU:has_word u(strlit "off")(n2w off)).
{ unfold has_word;rewrite(keeps_local_sound(strlit "off")(account_balance_scan,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Cursor. }
assert(CodeU:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Scan);exact Code).
destruct(account_string_fields_result u last out off n ret CodeU Room Off Small Count OutU OffU Tail)as((G & W) & Width).
assert(Gu:globals u=globals s)by exact(f_equal snd Data).
split;[|exact Width].
split;[change(globals last=globals s);rewrite G,Gu;reflexivity|].
intros a Around;change(memory last a=memory s a);rewrite W by exact Around.
exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.

Definition account_encoder_frame {F}(s t:state 64 F)(out scratch:word 64):=
globals t=globals s /\
forall a,
(w2n a+8<=w2n out \/w2n out+110<=w2n a) ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
memory t a=memory s a.

Theorem returning_account_encoder_result {F}(s t:state 64 F) out ret:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+134<=dimword 64 ->
(forall scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->
evaluate(function_body guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
exists scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) /\account_encoder_frame s t out scratch /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Out Room ScratchFits Run;rewrite account_encoder_checked in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value & last & [= <-] & Body & ->).
set(z:=set_var(strlit "off")(ValWord(n2w 2))s)in *.
assert(Off:has_word z(strlit "off")(n2w 2)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(OutZ:has_word z(strlit "out")out).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
set(dst:=(out+n2w 2)%w).
assert(Destination:w2n dst=w2n out+2)by(unfold dst;apply frame_slot_offset;lia).
pose proof(account_local_add z _ _ _ _ OutZ Off)as Address.
change(eval z account_field_destination=Some(ValWord dst))in Address.
pose proof(account_nonce_effect z dst (loc "nonce") Code Address ltac:(lia))as Nonce.
destruct(account_field_appended z last _ _ dst out 2 9 (strlit "w") _ ret
Code OutZ Off ltac:(discriminate)ltac:(discriminate)Destination Nonce Body)
as(a & fin & n & N & Ca & Oa & Fa & _ & (Ga & Wa) & Words & Gl & Ml).
assert(First:evaluate(Seq(balance_lane 3 0)(write_balance(List.tl balance_lanes)scanned_balance),a)=
(Some(panSem.Return ret),fin))by exact Words.
destruct(returning_sequence (balance_lane 3 0) _ a fin ret eq_refl First)as(after & Call & _).
destruct(call_none _ _ _ _ Call)as(body & ls & rt & value & last_call & Enter & _ & _).
destruct(checked_scalar_call_argument a (strlit "st_be64") _ body ls rt _ _ _
0%nat(strlit "p")(Var Global hash_key)Ca Enter balance_st_be64_decl eq_refl eq_refl)
as(scratch & _ & Ha & _).
change(FLOOKUP(globals a)hash_key=Some(ValWord scratch))in Ha.
assert(Hash:FLOOKUP(globals s)hash_key=Some(ValWord scratch))by(rewrite Ga in Ha;exact Ha).
pose proof(ScratchFits scratch Hash)as Fit.
destruct(balance_lanes_write a fin balance_lanes scanned_balance scratch ret
ltac:(repeat constructor;cbn;lia)Ca Ha Fit Words)
as(b & Cb & Lb & (Gb & Wb) & Scan).
assert(Ob:has_word b(strlit "out")out)by(unfold has_word;rewrite Lb;exact Oa).
assert(Fb:has_word b(strlit "off")(n2w(2+n)))by(unfold has_word;rewrite Lb;exact Fa).
destruct(scanned_balance_writes b fin out (2+n) ret Cb Room ltac:(lia) Ob Fb Scan)as((Gf & Wf) & Width).
exists scratch;split;[exact Hash|split;[|exact Width]].
split;[change(globals last=globals s);rewrite Gl,Gf,Gb,Ga;reflexivity|].
intros cell Output Scratch;change(memory last cell=memory s cell).
rewrite Ml,Wf by exact Output;rewrite Wb by exact Scratch;apply Wa;lia.
Qed.

Theorem returning_account_encoder_frame {F}(s t:state 64 F) out ret:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+134<=dimword 64 ->
(forall scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->
evaluate(function_body guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
exists scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) /\account_encoder_frame s t out scratch.
Proof.
intros Code Out Room ScratchFits Run.
destruct(returning_account_encoder_result s t out ret Code Out Room ScratchFits Run)as(scratch & H & Frame & _).
exists scratch;auto.
Qed.
End Qz126b.

Module Qz126c.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzc6a Qzcc Qzc67 Qzca Qzc62 Qzc54 Qz96 Qzd Qze5 Qzb Qz22 Qzb2 Qzaf Qz9b Qz1e Qzb5 Qz8e9 Qz8af Qzc16 Qz3c6.

Open Scope N_scope.
Local Opaque evaluate.

Import Qzb2 Qzc54 Qz96 Qzc4 Qzb1 Qz8e9 Qz8af Qzc16 Qz3c6 Qzb Qz22.
Import Qzc62 Qzc9 Qz88 Qzc67 Qzca Qzc6b.
Theorem finish_fields_len {F}(s t:state 64 F) key (node top:word 64):
has_word s key node ->has_word s top_key top ->(top+n2w 56)%w<>(node+n2w 8)%w ->
evaluate(finish_node_fields key,s)=(None,t) ->
memory t(node+n2w 16)%w=memory s(top+n2w 56)%w.
Proof.
intros Node Top Apart Run.
unfold finish_node_fields in Run.
destruct(seq_done _ _ _ _ Run)as(u & PutPtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & PutLen & Tail).
destruct(copy_frame_field_effect key 8 48 s u node top Node Top PutPtr)
as(Lu & Gu & _ & KeepU).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact Node).
assert(Tu:has_word u top_key top)by(unfold has_word;rewrite Lu;exact Top).
destruct(copy_frame_field_effect key 16 56 u v node top Nu Tu PutLen)
as(_ & Gv & Len & KeepV).
unfold finish_witness_node,restore_slot in Tail.
destruct(seq_done _ _ _ _ Tail)as(last & SetTop & SetResult).
destruct(assignment_state _ _ _ _ SetTop)as(next & _ & ->).
destruct(assignment_state _ _ _ _ SetResult)as(result & _ & ->).
change(memory v(node+n2w 16)%w=memory s(top+n2w 56)%w);rewrite Len,KeepU;[reflexivity|exact Apart].
Qed.
Local Lemma branch_fields_suffix:
exists guard,branch_payload_finish=
Seq(If guard (Call (Some(None,None))(strlit "mpt_fail")[Const(n2w 9)]) Skip)
(finish_node_fields branch_node_key).
Proof. eexists;reflexivity. Qed.

Theorem last_branch_len {F}(s t:state 64 F) hp fp sp arr branch top lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key branch ->has_word s top_key top ->
live branch ->kinds branch=branch_block ->
witness_forest s hp lo hi kinds live ->
evaluate(branch_value_scope,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->has_word t top_key prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a) /\
(w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind (Layout & Graph & Values) Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_ & Low & High & _);change(w2n heap_limit)with scratchStart in Low;lia. }
assert(Span:trie_witness_span lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(decoded_witness_branch_value s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia) Span Run)
as(written & last & Value & Node & Code & Finish & Mem & Leave & Locals & Keep).
assert(New:witness_forest written hp lo hi kinds live).
{ split;[exact Layout|].
refine(witness_branch_writes_value(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard & Suffix);rewrite Suffix in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Valid & End).
pose proof(mpt_fail_guard _ _ written u Code Valid)as ->.
assert(T:has_word written top_key top)by exact(Locals top_key top ltac:(discriminate) ltac:(discriminate) Top).
destruct(finish_witness_fields_keep_forest written last branch_node_key hp branch top lo hi
kinds live Node T Live New End)as(Forest & _ & Fields).
split;[unfold witness_forest;rewrite Mem;exact Forest|].
split;[|split].
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(finished_frame_footprint branch_node_key written last top branch prev (w2n sp)
Node T LinkW ltac:(lia) Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
- intros Low High.
assert(Space:w2n branch+176<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(A56:w2n(top+n2w 56)%w=w2n top+56)by(apply frame_slot_offset;lia).
rewrite Mem,(finish_fields_len written last branch_node_key branch top Node T).
+ rewrite Keep;[reflexivity|right;lia| |];intro E;apply(f_equal w2n)in E;rewrite A56,frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia.
+ intro E;apply(f_equal w2n)in E;rewrite A56,frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia.
+ exact End.
Qed.
End Qz126c.

Module Qz126d.
Import alist.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qz336 Qz2c0 Qz342 Qzc15.
Import Qzb6e Qz72e Qz8ea Qzb7c Qzb73.
Import Qz1050 Qz1051 Qz887 Qz5ee Qzb6a Qzb6b Qzb6c Qz405 Qz318.
Import Qzc4a Qzc8 Qzd2 Qzc4b Qz507 Qz8e4.
Import Qzc4f Qz395 Qzde Qzd7 Qzdb.
Import Qze4 Qz38c Qze3 Qzb4 Qze2 Qze1 Qz396 Qze0 Qzdd Qzc4 Qzb5 Qzc50 Qz9c Qz9d.
Import Qzc5e Qzc60 Qzc5c Qzc51 Qzc2a Qzc18 Qzf Qz1d5 Qza0 Qzbc Qzc7.
Import Qzc66 Qzc69 Qzc6e Qzd0 Qzb0.
Import Qzc64 Qzb3 Qzc2 Qz8e Qz197 Qz392 Qzb1.
Import Qzad Qz171 Qzea Qzac Qzb2 Qzc65 Qzc52 Qz1f Qz22 Qz8a Qzc1 Qzdf Qz99.
Import Qz397 Qzc48 Qzd3 Qz3c6 Qz8f0 Qzc16 Qzc49 Qzb48.
Import Qzc57 Qz9c3 Qzc74 Qzc56 Qz9be Qz9c1 Qz9c2 Qzc29 Qzaf Qz9b Qzd Qzb Qz1e Qz8e9 Qz257 Qzc78.

Import Qzc76 Qzc55 Qz8af Qzc53 Qz432 Qz1a0 Qz96.
Import Qzc4c Qzc5a Qzc5b Qzc61 Qzc6f Qzc70 Qzc71 Qzc54 Qzc79 Qzc75 Qzc77 Qz1053.
Import Qz125d Qzae Qzc6d Qz434 Qz44f.
Open Scope N_scope.
Local Opaque evaluate.
(* Record-level companions of the decoder loop: each active record keeps its node encoding length at +56 (<=hi),
   the branch nodes of active branch records are distinct, and a pending result (mode 0) is none of them. *)
Fixpoint record_extras(m:word_heap)(top:word64)(frames:list witness_frame)(hi:N):Prop:=
match frames with []=>True |_::rest=>(exists w,m(top+n2w 56)%w=panSem.Word w /\w2n w<=hi) /\
record_extras m(theWord(m top))rest hi end.
Fixpoint record_brs(m:word_heap)(top:word64)(frames:list witness_frame):list word64:=
match frames with []=>[] |f::rest=>match f with ExtensionFrame=>[] |BranchFrame _=>[theWord(m(top+n2w 16)%w)] end ++
record_brs m(theWord(m top))rest end.
Fixpoint chain_cells_keep(m m':word_heap)(top:word64)(frames:list witness_frame):Prop:=
match frames with []=>True |_::rest=>m' top=m top /\m'(top+n2w 16)%w=m(top+n2w 16)%w /\m'(top+n2w 56)%w=m(top+n2w 56)%w /\
chain_cells_keep m m'(theWord(m top))rest end.
Lemma chain_cells_records m m' top frames hi:chain_cells_keep m m' top frames ->
record_extras m top frames hi ->record_extras m' top frames hi /\record_brs m' top frames=record_brs m top frames.
Proof.
revert top;induction frames as[|f rest IH];intros top K R;[split;[exact Logic.I|reflexivity]|].
destruct K as(K0 & K16 & K56 & Kr);destruct R as(W & Rr).
destruct(IH _ Kr Rr)as(Rr' & Br).
split;[split;[rewrite K56;exact W|rewrite K0;exact Rr']|].
cbn[record_brs];rewrite K0,Br;destruct f;[reflexivity|rewrite K16;reflexivity].
Qed.
(* Every record cell at or above the chain floor survives a write that misses the chain except the head's 32/40/80. *)
Lemma chain_cells_from_frame m m' lo top frames:witness_chain m lo scratchEnd top frames ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->m' a=m a) ->
chain_cells_keep m m' top frames.
Proof.
destruct frames as[|f rest];intros Ch Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P D E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Ne0:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
split;[apply Keep;[lia|apply Ne0;lia|apply Ne0;lia|apply Ne0;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
assert(Deep:forall a,w2n top+88<=w2n a ->m' a=m a).
{ intros a A;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia. }
rewrite Link;cbn[theWord].
clear Keep Link;revert prev Tail Deep;generalize(w2n top+88)as low;intros low prev Tail Deep;revert prev low Tail Deep;induction rest as[|g more IH];intros prev low Tail Deep;[exact Logic.I|].
destruct Tail as(_ & Lo' & Hi' & _ & prev' & Link' & Tail').
assert(Off':forall o,o<88 ->w2n(prev+n2w o)%w=w2n prev+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi';change(dimword 64)with 18446744073709551616;lia).
split;[apply Deep;lia|split;[apply Deep;rewrite Off';lia|split;[apply Deep;rewrite Off';lia|]]].
rewrite Link';cbn[theWord];apply(IH prev' (w2n prev+88) Tail');intros a A;apply Deep;lia.
Qed.
Definition asm_extras {F}(s:state 64 F) top frames mode live kinds hi:=
decoded_extras s live kinds /\record_extras(memory s)top frames hi /\NoDup(record_brs(memory s)top frames) /\
(mode=0 ->forall r,has_word s(strlit "result")r ->r=n2w 0 \/~List.In r(record_brs(memory s)top frames)).
(* Distinct live nodes have disjoint blocks, so in-block words of different nodes differ. *)
Lemma block_words_differ(hp n b:word 64) live kinds o p:trie_blocks(w2n hp)live kinds ->live n ->live b ->n<>b ->
o+8<=trie_block_bytes(kinds n) ->p+8<=trie_block_bytes(kinds b) ->(n+n2w o)%w<>(b+n2w p)%w.
Proof.
intros(Fit & Apart) In Ib Ne O P E;pose proof(Fit n In);pose proof(Fit b Ib);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia.
destruct(Apart n b In Ib Ne);lia.
Qed.
(* The branch resume step keeps the extras: only the branch's slot (now the pending result), its value/cache words
   (cache length copied from the record's +56 on completion) and the record cursor cells change. *)
Theorem branch_step_extras {F}(s t:state 64 F)(hp sp top branch child saved:word 64) slot rest live kinds hi:
trie_blocks(w2n hp)live kinds ->(forall n,live n ->n<>n2w 0) ->live branch ->kinds branch=branch_block ->
w2n hp<=w2n sp ->hi<=heapEnd ->slot<16 ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
memory s(top+n2w 16)%w=panSem.Word branch ->memory s top=panSem.Word saved ->
asm_extras s top(BranchFrame slot::rest)0 live kinds hi ->has_word s(strlit "result")child ->
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a) ->
memory t(slot_address branch slot)=panSem.Word child ->
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) ->
(slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w) ->
decoded_extras t live kinds /\chain_cells_keep(memory s)(memory t)top(BranchFrame slot::rest) /\
theWord(memory t(top+n2w 16)%w)=branch /\memory t top=panSem.Word saved.
Proof.
intros Blocks NZ Live Kind HS HiE Index Chain Br Link (( Cache & Edges) & Rec & Dup & Res) Child Keep SlotW L15 L14.
pose proof Chain as(_ & Low & High & _).
pose proof(proj1 Blocks branch Live)as BFit;rewrite Kind in BFit;cbn[trie_block_bytes]in BFit.
pose proof(w2n_lt hp)as HpL.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply frame_slot_offset;lia).
assert(Sl:forall j,j<16 ->w2n(slot_address branch j)=w2n branch+32+j*8)
by(intros j J;unfold slot_address;rewrite Bo by lia;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:forall a,w2n a<w2n hp ->a<>(top+n2w 32)%w /\a<>(top+n2w 40)%w)
by(intros a A;split;intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia).
assert(Other:forall n o,live n ->n<>branch ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1 Blocks n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
destruct(Heap(n+n2w o)%w ltac:(lia))as(H32 & H40).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)Blocks In Live Ne Fit ltac:(rewrite Kind;cbn[trie_block_bytes];lia))|exact H32|exact H40].
intros off Off;apply(block_words_differ hp n branch live kinds o off Blocks In Live Ne Fit).
rewrite Kind;cbn[trie_block_bytes];destruct Off as[->|[->|[->| ->]]];lia. }
assert(SlotKeep:forall j,j<16 ->j<>slot ->memory t(slot_address branch j)=memory s(slot_address branch j)).
{ intros j J D;destruct(Heap(slot_address branch j)ltac:(rewrite Sl by lia;lia))as(H32 & H40).
apply Keep;[left;rewrite Sl by lia;lia| |intro E;apply(f_equal w2n)in E;rewrite !Sl in E by lia;lia|exact H32|exact H40].
intros off Off E;apply(f_equal w2n)in E;unfold slot_address in E;rewrite !Bo in E by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia. }
assert(Scr:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intro E;subst a;rewrite Sl in A by lia;lia|exact N32|exact N40].
intros off Off E;subst a;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(BranchFrame slot::rest)Chain Scr)as Cells.
split;[|split;[exact Cells|split;[destruct Cells as(_ & K16 & _);rewrite K16,Br;reflexivity|destruct Cells as(K0 & _);rewrite K0;exact Link]]].
assert(BrIn:List.In branch(record_brs(memory s)top(BranchFrame slot::rest)))by(cbn[record_brs];rewrite Br;left;reflexivity).
assert(ChildNe:child<>branch).
{ destruct(Res eq_refl child Child)as[->|Out];[intro E;exact(NZ branch Live(eq_sym E))|intro E;subst;exact(Out BrIn)]. }
split.
- intros n In;destruct(Cache n In)as(Al & Dom & Len);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=branch))as[->|Ne].
+ destruct(N.eq_dec slot 15)as[->|S15].
* rewrite(L15 eq_refl);destruct Rec as((w & W & Wb) & _);rewrite W;cbn[theWord];lia.
* rewrite(L14 ltac:(lia));exact Len.
+ rewrite Other by(first[exact In|exact Ne|pose proof(trie_minimum_block(kinds n));lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(decide(n=branch))as[->|Ne].
+ rewrite Kind in E|-*;intros j J;destruct(N.eq_dec j slot)as[->|D].
* unfold slot_at;rewrite SlotW;cbn[theWord];exact ChildNe.
* unfold slot_at;rewrite SlotKeep by assumption;exact(E j J).
+ destruct(kinds n)eqn:K;try exact E.
* rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[trie_block_bytes];lia]);exact E.
* intros j J;unfold slot_at,slot_address;rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[trie_block_bytes];lia]);exact(E j J).
Qed.
End Qz126d.

Module Qz126e.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Import byte alignment.
Import Qzb1 Qzd4 Qz855 Qz854 Qzd5 Qz3b0 Qz96 Qz22.
Import Qz76 Qz11 Qzc7 Qzb2 Qzd9.
Import Qz856 Qz88e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma nibble_pairs_sound_at {F} d off p:nibble_pairs d off p ->forall (s t:state 64 F) b k x,
has_word s(strlit "out")(b+n2w k)%w ->has_word s(strlit "i")(n2w x) ->
k+2*(x+d)<=dimword 64 ->nibble_prefix s b(k+2*x+off) ->evaluate(p,s)=(None,t) ->nibble_prefix t b(k+2*(x+d)).
Proof.
induction 1 as [|off key src p Dk Ik Limit Pair IH];intros s t b k x D X Room Prefix Run.
- destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);replace (k+2*(x+d)) with (k+2*x+2*d) by lia;exact Prefix.
- destruct(normal_decl _ _ _ _ _ _ Run) as (v & z & Read & Steps & ->).
destruct(loaded_value_small s src v Read) as (w & -> & Small).
set(entry:=set_var key(ValWord w)s) in Steps.
assert(Keys:has_word entry key w /\has_word entry(strlit "out")(b+n2w k)%w /\has_word entry(strlit "i")(n2w x)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & O & I);destruct(seq_done _ _ _ _ Steps) as (u & A & Tail).
destruct(seq_done _ _ _ _ Tail) as (y & B & End).
destruct(byte_yields_nibble entry key w true K Small) as (hi & Hi & HSmall).
assert(Ad1:eval entry(nibble_address off)=Some(ValWord(b+n2w(k+2*x+off))%w))
by(rewrite(nibble_address_eval entry(b+n2w k)%w x off O I),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+off))with(k+2*x+off)by lia;reflexivity).
pose proof(append_nibble entry u b (k+2*x+off) _ _ hi Prefix ltac:(lia) Ad1 Hi HSmall A) as P1.
pose proof(store_byte_locals _ _ _ _ A) as L1;pose proof(store_byte_locals _ _ _ _ B) as L2.
assert(Keys:has_word u key w /\has_word u(strlit "out")(b+n2w k)%w /\has_word u(strlit "i")(n2w x)) by(unfold has_word;rewrite L1;auto).
destruct Keys as (Ku & Ou & Iu);destruct(byte_yields_nibble u key w false Ku Small) as (lo & Lo & LSmall).
replace (k+2*x+off+1) with (k+2*x+(off+1)) in P1 by lia.
assert(Ad2:eval u(nibble_address(off+1))=Some(ValWord(b+n2w(k+2*x+(off+1)))%w))
by(rewrite(nibble_address_eval u(b+n2w k)%w x(off+1)Ou Iu),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+(off+1)))with(k+2*x+(off+1))by lia;reflexivity).
pose proof(append_nibble u y b (k+2*x+(off+1)) _ _ lo P1 ltac:(lia) Ad2 Lo LSmall B) as P2.
replace(k+2*x+(off+1)+1) with (k+2*x+(off+2)) in P2 by lia.
apply(IH y z b k x);[unfold has_word;rewrite L2;exact Ou|unfold has_word;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
Lemma loop_nibble_prefix_at {F} full d p size b k:
nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->k+2*size<=dimword 64 ->
forall x (s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->has_word s(strlit "out")(b+n2w k)%w ->
nibble_prefix s b(k+2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size<y+d /\cursor t(strlit "i")(strlit "n")y size /\has_word t(strlit "out")(b+n2w k)%w /\nibble_prefix t b(k+2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember (size-x) as rem;revert x Heqrem.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct(N.leb_spec(x+d)size) as [Go|Done];[|injection E as <-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof(byte_assign_exit p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as (I & Narg).
assert(P:nibble_prefix u b(k+2*(x+d))) by(apply(nibble_pairs_sound_at d 0 p Shape (dec_clock s) u b k x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B,word_add_n2w in I'.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B,(proj1 WORD_ADD_0) in D'.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B,(proj1 WORD_ADD_0) in N'.
exact(IH (size-(x+d)) ltac:(lia)(x+d) eq_refl u t Go (conj I' N') D' P E).
Qed.
Theorem key_to_nibbles_at {F} (s t:state 64 F) b k n ret:
has_word s(strlit "out")(b+n2w k)%w ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->k+2*w2n n<=dimword 64 ->
nibble_prefix s b k ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->nibble_prefix t b(k+2*w2n n).
Proof.
intros D Narg Fits Cap Pre E;destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Run & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_four_body a b w eq_refl) Run) as (u & Wide & Tail).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_one_body a b w eq_refl) Tail) as (z & Narrow & Ret).
assert(DS:has_word start(strlit "out")(b+n2w k)%w) by(unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(loop_nibble_prefix_at true 4 nibble_four_body (w2n n)b k(proj1 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits Cap 0 start u ltac:(lia) Cur DS ltac:(rewrite N.mul_0_r,N.add_0_r;exact Pre) Wide) as (x & Bound & C & Du & Data).
destruct(loop_nibble_prefix_at false 1 nibble_one_body (w2n n)b k(proj2 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) Cap x u z (proj1 Bound) C Du Data Narrow) as (y & Stop & _ & _ & Full).
assert(Eq:y=w2n n) by lia;subst y;pose proof(return_zero_state _ _ _ Ret) as ->;exact Full.
Qed.
End Qz126e.

Module Qz126f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Import Qzda Qz126e Qz88e Qz856 Qz854 Qz855.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzaa Qz76 Qzc Qzab Qz1c Qz25.
Import SourceSemantics.
Import alignment.
Import Qzd4 Qzb1.
Import Qzd5 Qzd7 Qzd9 Qzd6.
Import Parameters.
Lemma compact_first_nibble {F} g src (s t:state 64 F) dst :
has_word s (strlit "out") dst -> has_word s (strlit "k") (n2w 0) ->
(exists w,eval s src=Some(ValWord w) /\w2n w<16) ->evaluate(compact_prefix g src,s)=(None,t) ->
exists k:N,k<=1 /\ has_word t (strlit "k") (n2w k) /\ nibble_prefix t dst k.
Proof.
intros D K(v & V & Sv) E;unfold compact_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _).
- destruct (seq_done _ _ _ _ E) as (u & W & SetK).
destruct (assignment_state _ _ _ _ SetK) as (one & [= <-] & ->).
assert(Dv:eval s(Var Local(strlit "out"))=Some(ValWord dst))by exact D.
destruct(small_store s u(Var Local(strlit "out"))src dst v Dv V Sv W)as(New & _).
exists 1;split;[lia|split;[unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
intros j J;assert(j=0)as ->by lia;rewrite(proj1 WORD_ADD_0);exact New.
- rewrite evaluate_eqn in E;injection E as <-;exists 0;split;[lia|split;[exact K|intros j J;lia]].
Qed.

Theorem compact_node_nibbles {F} (s t:state 64 F) hp fp sp p n val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
expanded_compact s t hp fp sp n val /\
(forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->nibble_prefix t hp(w2n len)).
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn_compact_to_nibbles body] in E.
apply after_mpt_guard in E;[|exact (proj1 M)].
Ltac decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (name & u & V & B & ->);clear E;rename B into E.
decl E byte0 Byte;destruct(loaded_value_small _ _ _ Byte)as(c0w & -> & C0s);decl E first_nibble First;decl E leaf Leaf.
destruct (op_returns_word _ _ _ _ Leaf) as (flag & ->).
decl E odd Odd;match type of E with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (Words:has_word start (strlit "p") p /\ has_word start (strlit "n") n /\ has_word start (strlit "is_leaf") flag).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (Ps & Ns & Fl).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & base & allocated & z & Size & L & Run & Init & ->).
cbn [extra.OPT_MMAP eval] in Size;rewrite Ns in Size;injection Size as <-.
assert (C:code start=guest_table) by exact (proj1 M);rewrite C in L.
destruct (alloc_array_call (n2w 2*n)%w b ls rt (dec_clock start) allocated hp fp sp base C Ptr O L Run) as (-> & Room & Pt & Ot & Mem).
decl Init k0 K0;injection K0 as <-.
match type of Init with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "out") hp /\ has_word entry (strlit "k") (n2w 0) /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\ has_word entry (strlit "is_leaf") flag).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Keys as (D & K & Pe & Ne & Fe).
destruct (seq_return_after _ _ _ _ _ (compact_prefix_no_return _ _) Init) as (u & Write & Tail).
assert(Kc:has_word entry(strlit "c0")c0w).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(byte_yields_nibble entry(strlit "c0")c0w false Kc C0s)as(nv & Ev & Sv).
destruct (compact_first_byte _ _ entry u hp D K Write) as (k & Max & Ku & Loc & G & High).
destruct (compact_first_nibble _ _ entry u hp D K (ex_intro _ nv(conj Ev Sv)) Write) as (k' & Max' & Ku' & Pre).
assert(k'=k)as ->.
{ unfold has_word in Ku,Ku';rewrite Ku in Ku';injection Ku' as Ke;
change(dimword 64)with 18446744073709551616 in Ke;rewrite !N.mod_small in Ke by lia;lia. }
assert (Kept:forall key w,key<>strlit "k" -> has_word entry key w -> has_word u key w)
by (intros key w Dif V;unfold has_word;rewrite Loc by exact Dif;exact V).
pose proof (Kept (strlit "p") p ltac:(discriminate) Pe) as Pu.
pose proof (Kept (strlit "n") n ltac:(discriminate) Ne) as Nu.
pose proof (Kept (strlit "out") hp ltac:(discriminate) D) as Du.
pose proof (Kept (strlit "is_leaf") flag ltac:(discriminate) Fe) as Fu.
destruct (call_then_return _ _ _ u _ _ Tail) as (vs & pc & ls2 & sh & result0 & done0 & Args & Look & Convert & Ret).
cbn [extra.OPT_MMAP eval] in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as <-.
repeat rewrite (proj1 WORD_ADD_0) in Look.
assert (Mu:mapped u) by (eapply mapped_preserved;[exact Write|exact (mapped_preserved _ _ _ _ Run M)]).
rewrite (proj1 Mu) in Look.
pose proof (compact_allocation_nonwrapping (ValWord(p+n2w 1)%w) n (ValWord(hp+n2w k)%w) pc ls2 sh (dec_clock u) done0 result0 Mu Look Convert) as (NZ & Fits & Width).
rewrite Width in Room.
assert (Sub:w2n(n-n2w 1)%w=w2n n-1) by (rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n n);lia);reflexivity).
assert (Plus:w2n(hp+n2w k)%w=w2n hp+k) by (apply frame_slot_offset;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct (expand_range _ _ _ _ _ _ (dec_clock u) done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia) Convert) as (Gt & Mt).
assert(NibT:nibble_prefix done0 hp(k+2*w2n(n-n2w 1)%w)).
{ assert(Dk:FLOOKUP guest_table (strlit "key_to_nibbles")=
Some ([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
pose proof Look as L2;unfold lookup_code in L2;rewrite Dk in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>apply(key_to_nibbles_at st done0 hp k(n-n2w 1)%w result0) end;[| |rewrite Sub;lia|rewrite Sub;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia|exact Pre|exact Convert];
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP set_locals locals] in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn [option.OPTION_BIND] in Ret;repeat rewrite (proj1 WORD_ADD_0) in Ret.
match type of Ret with context [if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
assert(LenW:w2n(n2w k+n2w 2*(n-n2w 1))%w=k+2*w2n(n-n2w 1)%w).
{ unfold word_add,word_mul;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616 in *.
change (2 mod 18446744073709551616) with 2;rewrite Sub,!N.mod_small by lia;lia. }
split.
2:{ intros len leaf Eq;injection Eq as <- <-;rewrite (proj1 WORD_ADD_0),LenW;exact NibT. }
unfold expanded_compact;exists (n2w k+n2w 2*(n-n2w 1))%w,flag;split;[rewrite (proj1 WORD_ADD_0);reflexivity|split].
- unfold word_add,word_mul;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616 in *.
change (2 mod 18446744073709551616) with 2;rewrite Sub,!N.mod_small by lia;lia.
- split;[exact Room|split;[|split;[exact Ot|]]].
+ change (arena_pointers done0 (heap_next hp (n2w 2*n)%w) fp sp);unfold arena_pointers;rewrite Gt;change (arena_pointers u (heap_next hp (n2w 2*n)%w) fp sp);unfold arena_pointers;rewrite G;exact Pt.
+ intros a Above;change (memory done0 a=memory s a).
assert (Ceil:w2n(heap_next hp (n2w 2*n)%w)<=w2n sp) by (destruct Ot as (_ & A & B & Lw & _);lia).
rewrite Mt by (right;rewrite Plus,Sub;clear -Room NZ Max Above Ceil;lia).
change (memory u a=memory s a);rewrite High by (right;clear -Room NZ Above Ceil;lia).
change (memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz126f.

Module Qz1270.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Import Qzdc Qzde Qz392 Qz393 Qz394 Qzd7.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Import Qzc7 Qza1 Qza2 Qzae.
Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.
Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzaa Qz76 Qzc Qzab Qz1c Qz25.
Import SourceSemantics.
Import alignment.
Import Qzd4 Qzb1.
Import Qzd5 Qzd7 Qzd9 Qzd6.
Import Parameters.
Import Qz395 Qzda Qz126f Qz856 Qz545 Qz854 Qz1053.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Corollary compact_call_nibbles {F} p n pc ls sh (s t:state 64 F) hp fp sp val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> expanded_compact s t hp fp sp n val /\
(forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->nibble_prefix t hp(w2n len)).
Proof.
assert (D:FLOOKUP guest_table (strlit "compact_to_nibbles")=
Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_compact_to_nibbles,Comb [One;One;One])))
by (vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply compact_node_nibbles in E;[exact E|exact M|exact P|exact O| |];
match goal with |- has_word _ ?key ?word => change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord word)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem pair_prefix_paths {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ arena_pointers entry hp' fp sp /\ ordered_arenas hp' fp sp /\ w2n hp<=w2n hp' /\
old_heap_words s entry hp /\ has_word entry (strlit "arr") arr /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
FLOOKUP (locals entry) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(compact_continuation,entry)=(Some(panSem.Return out),final) /\
path=hp /\ w2n hp+w2n len<=w2n hp' /\ nibble_prefix entry path(w2n len) /\ be entry=be s.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
pose proof (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & key & size & total & ->).
assert (Fr:Qzc8.framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(compact_call_old_heap _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as Old;destruct (compact_call_nibbles _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as ((len & flag & -> & Fit & Room & Pt & Ot & High2) & Nib) end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(heap_next hp (n2w 2*size)%w),hp,len,flag.
split;[exact (mapped_preserved _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change (memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as (_ & H & Fp & _);lia.
- split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[reflexivity|split;[lia|split;[exact(Nib len flag eq_refl)|]]]]]]]]]].
8:{ destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & B2 & _).
cbn[set_var set_locals be]in B1,B2|-*;rewrite B1;exact B2. }
all:try reflexivity;try exact Finish;
unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
(* A nibble slice survives any memory change that keeps the words below an aligned bound covering it. *)
Lemma nibble_prefix_frame {F}(s t:state 64 F)(key:word 64) n(bound:word 64):
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n bound ->memory t a=memory s a) ->
w2n key+n<=w2n bound ->aligned 3 bound ->n<dimword 64 ->w2n key+n<dimword 64 ->
nibble_prefix s key n ->nibble_prefix t key n.
Proof.
intros D Be Old Fit Al Nd Kd Pre j J;destruct(Pre j J)as(w & L & Sm);exists w;split;[|exact Sm].
unfold loaded_byte,mem_load_byte in *;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n bound).
{ rewrite byte_align_w2n.
assert(P:w2n(key+n2w j)%w=w2n key+j)by(apply frame_slot_offset;lia).
rewrite P;apply aligned_iff in Al;change(w2n bound mod 8=0)in Al.
assert(Bd:w2n bound=w2n bound/8*8)by(pose proof(N.div_mod(w2n bound)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n bound/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
rewrite Old by exact A;exact L.
Qed.
End Qz1270.

Module Qz1271.
Import alist.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qz336 Qz2c0 Qz342 Qzc15.
Import Qzb6e Qz72e Qz8ea Qzb7c Qzb73.
Import Qz1050 Qz1051 Qz887 Qz5ee Qzb6a Qzb6b Qzb6c Qz405 Qz318.
Import Qzc4a Qzc8 Qzd2 Qzc4b Qz507 Qz8e4.
Import Qzc4f Qz395 Qzde Qzd7 Qzdb.
Import Qze4 Qz38c Qze3 Qzb4 Qze2 Qze1 Qz396 Qze0 Qzdd Qzc4 Qzb5 Qzc50 Qz9c Qz9d.
Import Qzc5e Qzc60 Qzc5c Qzc51 Qzc2a Qzc18 Qzf Qz1d5 Qza0 Qzbc Qzc7.
Import Qzc66 Qzc69 Qzc6e Qzd0 Qzb0.
Import Qzc64 Qzb3 Qzc2 Qz8e Qz197 Qz392 Qzb1.
Import Qzad Qz171 Qzea Qzac Qzae Qzb2 Qzc65 Qzc52 Qz1f Qz22 Qz8a Qzc1 Qzdf Qz99.
Import Qz397 Qzc48 Qzd3 Qz3c6 Qz8f0 Qz44f Qz434 Qzc16 Qzc49 Qzb48.
Import Qzc57 Qz9c3 Qzc74 Qzc56 Qz9be Qz9c1 Qz9c2 Qzc29 Qzaf Qz9b Qzd Qzb Qz1e Qz8e9 Qz257 Qzc78.

Import Qzc76 Qzc55 Qz8af Qzc53 Qz432 Qz1a0 Qz96.
Import Qzc4c Qzc5a Qzc5b Qzc61 Qzc6f Qzc70 Qzc71 Qzc54 Qzc79 Qzc75 Qzc77 Qz1053.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz125d Qz922 Qzb0 Qzc7 Qzc8.
Local Opaque guest_table.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_leaf_keys {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n /\
memory t(hp+n2w 32)%w=panSem.Word path /\memory t(hp+n2w 40)%w=panSem.Word path_len /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qzc8.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & BelowF & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(published_leaf_key_fields make made hp path path_len ptr len result C (proj1 Pointers) (proj1(proj2 Ordered)) A B X Y Construct)as(K32 & K40).
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _ & Outside).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & Stored2 & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
- change(memory last'(hp+n2w 32)%w=panSem.Word path);rewrite Mem,Keep2,Keep1;[exact K32| |];
intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 40)%w=panSem.Word path_len);rewrite Mem,Keep2,Keep1;[exact K40| |];
intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- intros a Low;change(memory last' a=memory s a);rewrite Mem.
pose proof(w2n_lt hp)as HL;pose proof Ord as(_ & Hl & Fp & _);change scratchStart with 2952790016 in Hl,Fp.
assert(N8:a<>(hp+n2w 8)%w)by(intro E;subst a;rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N16:a<>(hp+n2w 16)%w)by(intro E;subst a;rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep2 by exact N16;rewrite Keep1 by exact N8.
change(memory made a=memory s a);rewrite Outside by(left;lia).
change(memory parsed a=memory s a);apply(proj2(proj2 BelowF));lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Be & _);exact Be.
Qed.
End Qz1271.

Module Qz1272.
Import alist.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb96 Qzb82 Qzb76 Qzb81 Qzb6d Qzb94 Qzf2 Qz3f0 Qz936 Qz8e9 Qz428 Qzaf Qz1a0 Qzb57 Qz452 Qz8a Qz3f4 Qz419 Qz3aa Qzb2 Qz41e Qz41d.
Import Parameters.
Import Qzb85 Qzb8a Qzb8c Qzb8f Qzb82 Qzb95 Qzb90 Qzb94 Qzb81 Qzb76 Qz936 Qzb6d Qz3f0 Qz3aa Qzaf Qz384 Qz3f3 Qz8e9 Qz428 Qzb57 Qzb92 Qz3ee Qz3f4 Qz1d1 Qzb2.
Import alignment.
Import Qzb90 Qzb94 Qz72b Qz72a.
Import Qz41d.
Import Qzb6f Qz3f1.
Import Qzb88 Qzb89 Qzb84 Qzb82 Qzaf Qzb87 Qz9a.
Import Qzb5c Qzb58 Qz432 Qz463.
Import Qzb8b Qzb81 Qzb57 Qzb2.
Import Qzb7d Qzb7e Qzb7f Qzb73 Qz8b4 Qz72e Qz3f6 Qz258 ProtectedGlobal.
Import Qzb7c Qz724.
Import Qzb6e Qzb48 Qzb6a Qz8ea Qz891 Qz8aa Qz91d Qz91e Qz923 Qz856 Qz854 Qz545.
Import Qz1f Qz384 Qzb93 Qzb8e Qz3f4 Qz3f0 Qz3aa.
Import Qzb91 Qzc Qz343.
Import Qz822.
Import Qzb92 Qz8a Qz2f5.
Import Qzb8d Qzf2 Qz3f3 Qz1d1 Qz44f Qz434 Qz8af Qz3c6 Qz419 Qz3ed.
Import Qzb74 Qzb76 Qzb72 Qzb80 Qzb6d Qz452 Qz936 Qz8e9 Qz1a0 Qz428 Qz41a.
Import Qz87e.
Import finite_map alist.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d0 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz344 Qz197 Qz385 Qz896 Qz898 Qz734.
Import Qz899 Qz3a9 Qz2fc Qz101 Qz5cd Qzf5.
Import Qz8a2 Qz30c Qz30f.
Import Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz428 Qz3c6 Qz424 Qz422 Qz434 Qz96 Qz8b3.
Import Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.
Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.

Import Qz435 Qz42f Qz44f Qzb57.
Import Qz506 Qz3f0 Qz41e.
Import Qzb5c Qzb5b Qz729 Qzc7.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz91e.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Import panSem.
Import asm.
Import Qzc36 Qzb8d Qz336 Qz822 Qz2e9.
Import Qzb6d Qz452 Qz72a Qz41b Qz936 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Import Qzb97 Qzb96 Qzb95 Qzb90 Qzb89 Qzb8a Qzb8b Qzb8c Qzb80 Qzb7e Qzb6f Qzb94 Qzb92 Qzb91 Qzb93 Qzb8e Qzb81 Qzb5c Qzb72 Qzb5b Qzb74 Qzb7f Qz1047 Qzb76 Qz104f Qzc54 Qzc53.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Import Qzd Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d.
Import Qz19b Qz9b Qzb0 Qzf Qzb4 Qz19a.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz3ff Qz3fc Qz3fd Qz3fe.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import Qz407.
Import Qz408 Qz40a Qz409.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz414.
Import Qz41f Qz44d Qz451 Qz44e Qz44b.
Import Qz43a Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Import Qz8de Qz8e3.
Import Qz44f.
Import Qz3ed Qz99 Qz3d4 Qz2c1.
Import Qzb6e Qz724.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Import Base.
Import Qz336 Qz2c0 Qz342 Qzc15.
Import Qzb6e Qz72e Qz8ea Qzb7c Qzb73.
Import Qz1050 Qz1051 Qz887 Qz5ee Qzb6a Qzb6b Qzb6c Qz405 Qz318.
Import Qzc4a Qzc4b Qz507 Qz8e4.
Import Qzc4e Qz3c2.
Import Qzb8 Qzd2 Qzc8.
Import Qzc4f Qz395 Qzde Qzd7 Qzdb.
Import Qze4 Qz38c Qze3 Qzb4 Qze2 Qze1 Qz396 Qze0 Qzdd Qzc4 Qzb5 Qzc50 Qz9c Qz9d.
Import Qzc5e Qzc60 Qzc5c Qzc51 Qzc2a Qzc18 Qzf Qz1d5 Qza0 Qzbc Qzc7.
Import Qzc66 Qzc69 Qzc6e Qzd0 Qzb0.
Import Qzc64 Qzb3 Qzc2 Qz8e Qz197 Qz392 Qzb1.
Import Qzad Qz171 Qzea Qzac Qzae Qzb2 Qzc65 Qzc52 Qz1f Qz22 Qz8a Qzc1 Qzdf Qz99.
Import Qz397 Qzc48 Qzd3 Qz3c6 Qz8f0 Qz44f Qz434 Qzc16 Qzc49 Qzb48.
Import Qzc57 Qz9c3 Qzc74 Qzc56 Qz9be Qz9c1 Qz9c2 Qzc29 Qzaf Qz9b Qzd Qzb Qz1e Qz8e9 Qz257 Qzc78.

Import Qzc76 Qzc55 Qz8af Qzc53 Qz432 Qz1a0 Qz96.
Import Qzc4c Qzc5a Qzc5b Qzc61 Qzc6f Qzc70 Qzc71 Qzc54 Qzc79 Qzc75 Qzc77 Qz1053.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzc4f Qz125d Qz1270 Qz1271 Qz91e Qz91d Qz891 Qz8aa Qz856 Qz1053 Qz3c6.
Import alignment.
(* Old key paths survive any change that keeps memory below the old heap pointer; new nodes lie at or above it. *)
Lemma old_paths_survive {F}(s t:state 64 F)(hp next:word 64) live kinds more ks:
separated_graph_paths s(w2n hp)live kinds ->trie_blocks(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
forall n,live n ->path_block(ks n) ->exists key len,memory t(n+n2w 32)%w=Word key /\memory t(n+n2w 40)%w=Word len /\
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Sep Blocks Al Grow D Be Old Fresh Same n In Pb.
rewrite Same in Pb by exact In.
destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HL.
assert(Pb40:40+8<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn[trie_block_bytes];lia).
exists key,len;split;[rewrite Old;[exact P|rewrite frame_slot_offset by lia;lia]|split;[rewrite Old;[exact L|rewrite frame_slot_offset by lia;lia]|split]].
- destruct Sl as[Z|(Kf & Pre)];[now left|right].
split;[lia|].
apply(nibble_prefix_frame s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m & Im & Lo & Hi).
destruct(Fresh m Im)as[Om|Nm].
+ apply(Dj x Cx);exists m;split;[exact Om|rewrite <-(Same m Om);lia].
+ destruct Cx as(i & I & ->).
destruct Sl as[Z|(Kf & _)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite byte_align_w2n in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
(* A fresh path node whose key slice lies between the old heap pointer and the node itself. *)
Lemma new_path_disjoint(key len base:word 64) live kinds more ks(hp:word 64):
w2n hp<=w2n key ->w2n key+w2n len<=w2n base ->trie_blocks(w2n hp)live kinds ->aligned 3 hp ->
(forall n,more n ->live n \/n=base) ->(forall n,live n ->ks n=kinds n) ->
disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Lo Hi Blocks Al More Same x(i & I & ->)(m & Im & L & U).
rewrite byte_align_w2n in L,U.
assert(P:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt base);lia).
rewrite P in L,U;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate)).
assert(Q:w2n key+i<8+(w2n key+i)/8*8)by(pose proof(N.mod_lt(w2n key+i)8 ltac:(discriminate));pose proof(N.div_mod(w2n key+i)8 ltac:(discriminate));lia).
destruct(More m Im)as[Om| ->].
- pose proof(proj1 Blocks m Om);rewrite(Same m Om)in U.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Dv:w2n hp/8<=(w2n key+i)/8)by(apply N.div_le_mono;[discriminate|lia]).
lia.
- lia.
Qed.

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.
Theorem decoded_step_rows_be {F}(s t:state 64 F) hp fp sp ptr rem lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=null_child /\arena_pointers t hp fp sp) \/
exists (count:word 64)(entry final:state 64 F),
let next:=heap_next hp(n2w(w2n count*16)) in
mapped entry /\arena_pointers entry next fp sp /\ordered_arenas next fp sp /\
w2n hp+w2n count*16<=w2n next /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")rem /\be entry=be s /\
memory t=memory final /\globals t=globals final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold function_body in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & last & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & finish & _ & Err & ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in * end.
destruct(after_caught_rlp _ _ _ _ start finish _ (proj1 Map) Err)
as(args & body & ls & rt & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:Qzc8.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(full_framed _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped & Order & (Pointers & (_ & BeP & _) & _)).
destruct(full_slice_endpoint ptr rem value
(guest_full_slice ptr rem body ls rt (dec_clock start) parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag & data & len & -> & Lo & Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(before_list _ _ before finish out (proj1 Mapped) Tail)as[(Returned & ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_witness_list_descriptors before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia) ltac:(lia) Cap List)
as(count & entry & final & M & (Size & Ap & Op & (_ & BeE & _) & _) & Arr & Rows & Keep & Gl & Mem & Choice).
assert(Pe:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:has_word entry(strlit "n")rem)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
assert(BeS:be entry=be s)by(rewrite BeE;unfold before;cbn[set_var set_locals be];rewrite BeP;reflexivity).
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj BeS(conj Mem(conj Gl Choice))))))))))).
Qed.
End Qz1272.

Module Qz1273.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd1 Qzae Qzb2 Qzaf Qz9b Qzc54 Qzc67 Qzca Qzcc Qzb0 Qz96 Qz8e5 Qzd Qzb Qz1e Qz8e9 Qz8af Qz8f0 Qzc16 Qz3c6 Qz434 Qz22 Qz8a Qz197 Qz12c Qz1a0 Qz392 Qzf Qz2c0.
Import Parameters.
Import Qzd1 Qze5 Qzc64 Qzc53 Qzc65 Qzc52 Qzc51 Qzae Qzb2 Qzaf Qz9b Qzc54 Qz8e9 Qz8af Qz96 Qz1e Qz434 Qzb Qzb0 Qz99.
Import Qzc68 Qzc69 Qz126c Qz125d Qz126d Qzb6a.
Open Scope N_scope.
Local Opaque evaluate.
Theorem ext_resume_cells {F}(s t:state 64 F) hp fp sp top child lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_extension,s)=(None,t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
witness_forest t (heap_next hp(n2w 56)) lo hi ks more /\
old_heap_words s t hp /\
(w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(hp+n2w 16)%w=memory s(top+n2w 56)%w) /\
memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(scalar_load_word _ _ _ P)as(nib & ->).
destruct(scalar_load_word _ _ _ Q)as(len & ->).
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & Lim & _ & Keep) & Allocated).
destruct(extension_publishes_child callee alloc hp nib len child (ValWord hp)(proj1 M)(proj1 Arena)Nib Len Ch Call)as(_ & Link).
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi ks more Ex T (or_intror eq_refl) Allocated Finish)as(End & _ & Bound).
assert(HSp:w2n(heap_next hp(n2w 56))<=w2n sp)by(destruct Order as(_ & _ & C & D & _);change(w2n heap_limit)with scratchStart in Lim;lia).
split;[exact End|split;[|split]].
2:{ intros Low High.
assert(T56:w2n(top+n2w 56)%w=w2n top+56)by(apply frame_slot_offset;lia).
pose proof(w2n_lt(heap_next hp(n2w 56))).
change(memory y(hp+n2w 16)%w=memory s(top+n2w 56)%w).
rewrite(finish_fields_len entry y(strlit "ex")hp top Ex T).
- change(memory alloc(top+n2w 56)%w=memory s(top+n2w 56)%w);rewrite Keep;[reflexivity|right;rewrite T56;lia].
- intro E;apply(f_equal w2n)in E;rewrite T56,frame_slot_offset in E by lia;lia.
- exact Finish. }
2:{ change(memory y(hp+n2w 48)%w=panSem.Word child);rewrite Bound;[exact Link| |];
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite frame_slot_offset in Older by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a (or_introl OldAddr)).
Qed.
Lemma record_brs_live {F}(s:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
forall b,List.In b(record_brs(memory s)top frames) ->live b.
Proof.
revert top;induction frames as[|f rest IH];intros top Act b I;[contradiction|].
destruct Act as(arr & prev & _ & _ & Br & Link & Tail).
cbn[record_brs]in I;rewrite Link in I;cbn[theWord]in I;apply in_app_or in I as[I|I].
- destruct f;[contradiction|].
destruct Br as(br & L & _ & B);rewrite B in I;cbn[theWord]in I;destruct I as[<-|[]];exact L.
- exact(IH prev Tail b I).
Qed.
Theorem ext_state_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays (memory s) top(ExtensionFrame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
asm_extras s top(ExtensionFrame::rest)0 live kinds hi ->hi<=heapEnd ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w 0) /\
has_word t(strlit "result")hp /\
witness_chain(memory t)(w2n sp)scratchEnd parent rest /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent rest /\
separated_record_arrays(memory t)parent rest ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\asm_extras t parent rest 0 more ks hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Asm HiE Run next ks more.
pose proof Chain as ChainC;pose proof Record as RecordC;pose proof Order as(HBase & _ & _ & _ & _ & HAl & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept & Len16 & Link48).
destruct(extension_resume_pops s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent & P & Result & Md & Ptr & Ord & Grow & Ch & _).
destruct Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved & Above).
assert(Same:parent=saved).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d & prev & _ & _ & _ & Link' & Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_ & prev & _ & Link' & _ & Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(NewNodes:witness_nodes_added_above(w2n hp)live more).
{ intros node [In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch parent rest (memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(preserve_active_witness_records s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+ exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+ split;[exact Database|].
split;[exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds)|].
destruct Asm as(XS & RecS & DupS & _).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(ExtensionFrame::rest)ChainC
(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
assert(LinkT:memory t top=panSem.Word parent)by(destruct Cells as(K0 & _);rewrite K0;exact Link).
pose proof(record_brs_live s hp lo hi kinds live top(ExtensionFrame::rest)RecordC)as BrsLive.
destruct RecS as((w & W & Wb) & _).
assert(BE:record_brs(memory t)parent rest=record_brs(memory s)parent rest)
by(pose proof BrsEq as X;cbn[record_brs app]in X;rewrite LinkT,Link in X;exact X).
split;[|split;[destruct RecT as(_ & RT);rewrite LinkT in RT;exact RT|split]].
* apply(decoded_extras_extend t live kinds hp extension_block(decoded_extras_old s t hp live kinds(proj1 Forest)XS Kept)).
-- intro L;pose proof(proj1(proj1 Forest)hp L);pose proof(trie_minimum_block(kinds hp));lia.
-- exact HAl.
-- apply fresh_cache_domain;[exact HBase|destruct Ord as(_ & OC & _);unfold next in *;lia|exact HAl].
-- rewrite(Len16 Low ltac:(lia)),W;cbn[theWord];lia.
-- rewrite Link48;cbn[theWord];intro EC;subst child;destruct Live as[Z|L];
[change(w2n(n2w 0:word 64))with 0 in HBase;rewrite Z in HBase;change sourceBase with 2701131776 in HBase;cbn in HBase;lia|
pose proof(proj1(proj1 Forest)hp L);pose proof(trie_minimum_block(kinds hp));lia].
* cbn[record_brs app]in DupS;rewrite Link in DupS;cbn[theWord]in DupS;rewrite BE;exact DupS.
* intros _ r R;right;unfold has_word in R,Result;rewrite Result in R;injection R as <-.
intro I;rewrite BE in I.
assert(L:live hp)by(apply(BrsLive hp);cbn[record_brs app];rewrite Link;exact I).
pose proof(proj1(proj1 Forest)hp L);pose proof(trie_minimum_block(kinds hp));lia.
Qed.
End Qz1273.

Module Qz1274.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzc6b Qzc3 Qzcb Qzcd Qzcc Qzb2 Qzaf Qz9b Qzae Qzc6a Qzc6c Qzc54 Qzc49 Qz3c6 Qz8e9 Qz8af Qzc16 Qz1e Qzb5 Qz9d Qz9c Qz96 Qzc4 Qz12c Qzb1 Qz22 Qzb Qz197 Qz8a Qz434 Qza8 Qzc53 Qzc51.

Open Scope N_scope.
Local Opaque evaluate.

Import Qzc6d Qz126c.
Local Lemma advancing_branch_occupancy {F}(s t:state 64 F) top guard:
has_word s top_key top ->
evaluate(If guard (Store(increment top_key(n2w 40))
(Op Add[panLang.Load One(increment top_key(n2w 40));Const(n2w 1)])) Skip,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(stored_value _ _ _ _ Run)as(value & Value).
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 40)Top) Value Run)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
Qed.

Theorem advance_branch_len {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s branch_node_key branch ->
has_word s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(advance_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a) /\
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\
(slot<15 ->forall a,a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(seq_done _ _ _ _ Run)as(u & Inc & Test).
destruct(assignment_state _ _ _ _ Inc)as(index & Step & ->).
pose proof(increment_eval s _ _ (n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as <-.
set(start:=set_var (strlit "i")(ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
assert(I:has_word start(strlit "i")(n2w(slot+1)))by apply bind_same.
assert(T:has_word start top_key top)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))top_key top ltac:(discriminate) Top)).
assert(B:has_word start branch_node_key branch)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))branch_node_key branch ltac:(discriminate)Br)).
rewrite I in Test;cbn [ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(seq_done _ _ _ _ Test)as(v & PutSlot & Finish).
pose proof(increment_eval start _ _ (n2w 32)T)as Addr;unfold increment,top_key in Addr.
destruct(stored_word start v _ (Var Local(strlit "i")) _ _ Addr I PutSlot)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ PutSlot)as(L & _).
destruct(seq_done _ _ _ _ Finish)as(z & StepSlot & StepMode).
destruct(assignment_state _ _ _ _ StepSlot)as(new_slot & _ & ->).
destruct(assignment_state _ _ _ _ StepMode)as(new_mode & _ & ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite frame_slot_offset in Fit by lia.
destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct Forest as(Layout & Graph & Values).
split.
+ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Old)).
+ split;[|split;[|split;[intro;lia|intros _ a D;exact(Keep a D)]]].
* intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold has_word,top_key in *;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
* intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(last_slot,start)=(None,t))in Test.
destruct(normal_decl _ _ _ _ _ _ Test)as(src & v & Read & Rest & ->).
rewrite(frame_load_value start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var (strlit "arr2")(ValWord arr)start)in Rest.
assert(A:has_word entry(strlit "arr2")arr)by apply bind_same.
assert(T':has_word entry top_key top)
by(exact(bind_other start (strlit "arr2")(ValWord arr)top_key top ltac:(discriminate)T)).
assert(B':has_word entry branch_node_key branch)
by(exact(bind_other start (strlit "arr2")(ValWord arr)branch_node_key branch ltac:(discriminate)B)).
destruct(last_branch_len entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End & Parent & Keep & Len).
split;[exact End|].
split;[|split;[|split;[|intro;lia]]].
+ intros prev Link;change(has_word (leave_local start v(strlit "arr2"))top_key prev).
apply leave_word;[discriminate|exact(Parent prev Above Link)].
+ intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
+ intros _;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);exact(Len Above Room).
Qed.
Theorem branch_resume_len {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
frame_fields(memory s)top(BranchFrame slot) ->
record_descriptor_array s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
witness_range_separated(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->live_child live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a) /\
memory t(slot_address branch slot)=panSem.Word child /\
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\
(slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
Proof.
intros M Arena Order Top Child Br (Index & Tag & Cursor) (Arr & Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper (Layout & Graph & Values) Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct(normal_decl _ _ _ _ _ _ Run)as(b & u & BRead & Body & ->).
rewrite(frame_load_value s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var (strlit "br")(ValWord branch)s)in Body.
assert(T:has_word outer top_key top)
by(exact(bind_other s (strlit "br")(ValWord branch)top_key top ltac:(discriminate)Top)).
destruct(normal_decl _ _ _ _ _ _ Body)as(i & v & Read & Updates & ->).
rewrite(frame_load_value outer top 32 (n2w slot) i T Cursor Read)in Updates.
set(entry:=set_var (strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:has_word entry top_key top /\has_word entry(strlit "i")(n2w slot) /\
has_word entry branch_node_key branch /\has_word entry(strlit "result")child).
{ unfold entry,outer,has_word,top_key,branch_node_key;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Te & I & B & Ch).
destruct(seq_done _ _ _ _ Updates)as(linked & PutChild & Rest).
destruct(seq_done _ _ _ _ Rest)as(ready & Occ & Advance).
destruct(evaluated_witness_branch_child entry linked (w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked & VLinked).
destruct(stored_word entry linked child_address(Var Local(strlit "result")) _ child
(child_address_eval entry branch slot B I)Ch PutChild)as(_ & Stored & KeepChild).
destruct(store_keeps_bindings _ _ _ _ PutChild)as(L & G).
assert(Tl:has_word linked top_key top)by(unfold has_word;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr & Gr & KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Forest:witness_forest ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Linked KeepHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(witness_node_word_avoids_range (w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a (32+slot*8) Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn [trie_block_bytes];lia)SeparatedRanges From To). }
assert(ReadyRows:bounded_descriptors ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr & len & Data & Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in *;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(mapped_preserved _ _ _ _ Occ(mapped_preserved _ _ _ _ PutChild M))).
assert(Ptrs:arena_pointers ready hp fp sp)by(unfold arena_pointers;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,has_word entry k w ->has_word ready k w).
{ intros k w W;unfold has_word;rewrite Lr,L;exact W. }
destruct(advance_branch_len ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order (Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End & Parent & Last & LenA & SameA).
split;[exact End|].
split;[|split;[|split;[|split]]].
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;lia. }
apply leave_word;[discriminate|apply leave_word;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
- change(memory v(slot_address branch slot)=panSem.Word child).
rewrite Last.
+ rewrite KeepOcc;[exact Stored|intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia].
+ left;rewrite ExactSlot;lia.
+ intros off Off E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by(pose proof(w2n_lt hp);destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+ intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intros S15;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);rewrite(LenA S15).
rewrite KeepOcc,KeepChild;[reflexivity| |].
+ change((top+n2w 56)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
+ intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
- intros Small;change(memory v(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
assert(B16:w2n(branch+n2w 16)%w=w2n branch+16)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
rewrite(SameA Small).
+ rewrite KeepOcc,KeepChild;[reflexivity| |].
* change((branch+n2w 16)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,B16 in E;lia.
* intro E;apply(f_equal w2n)in E;rewrite B16,frame_slot_offset in E by lia;lia.
+ intro E;apply(f_equal w2n)in E;rewrite B16,frame_slot_offset in E by lia;lia.
Qed.
End Qz1274.

Module Qz1275.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc6d Qzcf Qzcb Qzc64 Qzc53 Qzc65 Qzc52 Qzc51 Qzae Qzb2 Qzaf Qz9b Qzc54 Qz8e9 Qz8af Qz96 Qz1e Qz434 Qzb.

Open Scope N_scope.

Import Qz1274 Qz126d.
Theorem branch_state_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
asm_extras s top(BranchFrame slot::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->
evaluate(resume_branch,s)=(None,t) ->
exists parent frames mode,
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
arena_pointers t hp fp sp /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t hp lo hi kinds live /\
active_witness_records t hp lo hi kinds live parent frames /\
separated_record_arrays (memory t) parent frames kinds live /\
protected_witness_database t db arr n lo hi end_db /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child live node) \/
(mode=2 /\exists j,frames=BranchFrame j::rest /\has_word t(strlit "slot")(n2w j))) /\
asm_extras t parent frames mode live kinds hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Asm NZ HiE Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(branch_resume_len s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(New & Parent & Keep & SlotW & L15 & L14).
destruct(branch_step_extras s t hp sp top branch child saved slot rest live kinds hi(proj1 Forest)NZ Branch Kind HP HiE(proj1 Fields)
Chain Br Link Asm Child Keep SlotW L15 L14)as(XT & Cells & BrT & LinkT).
pose proof Asm as(_ & RecS & DupS & _).
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,witness_branch_value_offset off ->off+8<=trie_block_bytes(kinds branch)).
{ intros off H;unfold witness_branch_value_offset in H;rewrite Kind;cbn [trie_block_bytes].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index & _);rewrite Kind;cbn [trie_block_bytes];lia.
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))
as[(off & Off & Equal)|Outside].
+ exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+ exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
* intros off Off Eq;apply Outside;exists off;auto.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(active_record_observations_in_scratch top (BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above & _).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite frame_slot_offset in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in *;cbn [trie_block_bytes]in *;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I & _);lia.
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 32 Chain Ceiling A (or_introl eq_refl)).
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 40 Chain Ceiling A (or_intror(or_introl eq_refl))). }
destruct(active_records_avoid_witness_writes s t hp lo hi kinds live top (BranchFrame slot::rest)
Record Sep (proj1 Forest)Writes Scratch)as(After & Separated).
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Space & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db)(w2n hp)kinds live
node a off (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent & frames & mode & P & Md & End & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small & Slot & -> & ->)|(Last & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(advance_owned_branch_record _ _ _ _ _ _ _ _ slot (slot+1) After)|].
split;[exact Separated|split;[exact Database|split;[right;split;[reflexivity|exists(slot+1);auto]|]]].
split;[exact XT|split;[exact RecT|split;[|intro E;discriminate E]]].
change(NoDup(record_brs(memory t)top(BranchFrame slot::rest)));rewrite BrsEq;exact DupS.
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_ & older & _ & _ & _ & Stored & Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_ & older & _ & Stored & _ & TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|split;[left;split;[reflexivity|]|]]]].
+ exists branch;split;[exact Result|now right].
+ rewrite <-BrsEq in DupS;cbn[record_brs app]in DupS;rewrite BrT,LinkT in DupS;cbn[theWord]in DupS.
apply NoDup_cons_iff in DupS as(Out & DupT).
destruct RecT as(_ & RT);rewrite LinkT in RT;cbn[theWord]in RT.
split;[exact XT|split;[exact RT|split;[exact DupT|]]].
intros _ r R;right;unfold has_word in R,Result;rewrite Result in R;injection R as <-;exact Out.
Qed.
End Qz1275.

Module Qz1276.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzd0 Qzd1 Qzcb Qzc63 Qzc64 Qzc65 Qzc53 Qzc52 Qzae Qzac Qzb2 Qzaf Qz9b Qzc54 Qz8e9 Qz8af Qz8a Qz197 Qz22 Qzb Qz1e.
Import finite_map.
Import panSem.
Import Qzc69 Qzc6e Qzb2 Qzaf Qz9b Qzac Qzc54 Qzc64 Qzc53 Qzc65 Qzc52 Qz8e9 Qz8af Qzc61 Qz8a Qzb Qz8e Qz1e Qzb0 Qz99.
Import Qzc66 Qzc6f Qz125d Qz126d Qz1275 Qz1273 Qzb6a Qzae Qzc6 Qzd0 Qzc63 Qz96 Qz434 Qz44f Qz1051.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition resume_dispatch:prog 64:=
match resume_nonempty with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If (Cmp asm.Equal (panLang.Load One(increment top_key(n2w 8))) (Const(n2w 1)))
resume_extension resume_branch.
Proof. reflexivity. Qed.

Theorem hash_entry_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
evaluate(snd witness_loop,s)=(None,t) ->
exists entry last,
evaluate(selected_resume frame,entry)=(None,last) /\t=leave_local s last(strlit "hash") /\
mapped entry /\arena_pointers entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
witness_forest entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays (memory entry) top(frame::rest) kinds live /\
protected_witness_database entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w) /\
(forall a,memory entry a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) /\
unchanged_above s entry(w2n sp).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var (strlit "hash")hash s)in Body.
destruct(seq_done _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->has_word s key w ->has_word start key w).
{ intros key w Ne W;unfold start;apply bind_other;[congruence|exact W]. }
destruct(witness_resume_hash_keeps_forest start entry hp child lo hi kinds live Forest Live
(S (strlit "result")child ltac:(discriminate)Child) Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(live_child_header_bound kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(hash_store_effect start entry child sp
(S (strlit "result")child ltac:(discriminate)Child) HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
{ intros key w Ne W;unfold has_word;rewrite L;exact(S key w Ne W). }
assert(T:has_word entry top_key top)by exact(Locs top_key top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a (Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->witness_node_destination kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(active_records_avoid_witness_writes s entry hp lo hi kinds live top(frame::rest)
Records Separated (proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:protected_witness_database entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(witness_database_survives_node_writes s entry db arr n lo hi end_db
(w2n hp)kinds live Db (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia) Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(selected_resume frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply extension_kind_dispatch|eapply branch_kind_dispatch];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(mapped_preserved _ _ _ _ Store M)|split;[unfold arena_pointers;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb(conj Locs(conj Writes Above))))))).
Qed.
Lemma extras_hash_writes {F}(s e:state 64 F)(hp:word 64) live kinds:trie_blocks(w2n hp)live kinds ->decoded_extras s live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->decoded_extras e live kinds.
Proof.
intros Blocks(Cache & Edges) W;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m & Im & Eq);destruct(decide(n=m))as[->|Ne].
- pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(trie_minimum_block(kinds m));lia) Eq). }
split.
- intros n In;destruct(Cache n In)as(Al & Dom & Len);split;[exact Al|split;[exact Dom|]].
rewrite Keep by(first[exact In|pose proof(trie_minimum_block(kinds n));lia|lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Keep by(first[exact In|rewrite K;cbn[trie_block_bytes];lia|lia]);exact E.
+ intros j J;unfold slot_at,slot_address;rewrite Keep by(first[exact In|rewrite K;cbn[trie_block_bytes];lia|lia]);exact(E j J).
Qed.
Lemma asm_transfer {F}(s t:state 64 F) top frames mode live kinds hi:asm_extras s top frames mode live kinds hi ->
memory t=memory s ->(mode=0 ->forall r,has_word t(strlit "result")r ->has_word s(strlit "result")r) ->
asm_extras t top frames mode live kinds hi.
Proof.
intros(X & R & D & Res) Mem H;unfold asm_extras,decoded_extras,witness_edges,slot_at in *;rewrite Mem.
split;[exact X|split;[exact R|split;[exact D|]]].
intros Z r Rt;exact(Res Z r(H Z r Rt)).
Qed.
End Qz1276.

Module Qz1277.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzae Qz96 Qz923 Qz91d Qz8aa Qz8e9.
Open Scope N_scope.
(* Lower bounds on the nibble cells of stored path keys and of the extension records' keys, kept through the decoder. *)
Lemma nibble_cells_floor(key len:word 64) lo a:lo mod 8=0 ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->
nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i & I & ->).
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite frame_slot_offset by lia.
pose proof(N.div_mod lo 8 ltac:(discriminate)).
assert(lo/8<=(w2n key+i)/8)by(apply N.Div0.div_le_mono;lia).
nia.
Qed.
Lemma old_cells_survive {F}(s t:state 64 F)(hp:word 64) lo(live:word 64->Prop)(kinds ks:word 64->trie_block_kind):
path_cells_above s lo live kinds ->trie_blocks(w2n hp)live kinds ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,live n ->ks n=kinds n) ->
forall n,live n ->path_block(ks n) ->forall key len,memory t(n+n2w 32)%w=Word key ->memory t(n+n2w 40)%w=Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Above Blocks Old Same n In Pb key len K L.
rewrite Same in Pb by exact In.
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HpL.
assert(Big:56<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
assert(O32:w2n(n+n2w 32)%w=w2n n+32)by(apply frame_slot_offset;lia).
assert(O40:w2n(n+n2w 40)%w=w2n n+40)by(apply frame_slot_offset;lia).
rewrite Old in K by lia;rewrite Old in L by lia.
exact(Above n In Pb key len K L).
Qed.
Fixpoint record_above {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(lo:N):Prop:=
match frames with []=>True |f::rest=>
(f=ExtensionFrame ->forall key len,memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a) /\
record_above s(theWord(memory s top))rest lo end.
Lemma record_above_keep {F}(s t:state 64 F) lo top frames bound:
witness_chain(memory s)lo scratchEnd top frames ->record_above s top frames bound ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_above t top frames bound.
Proof.
revert top lo;induction frames as[|f rest IH];intros top lo Ch RA Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RA as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_above];split.
- intros E key len K L;rewrite KO in K,L by lia;exact(Head E key len K L).
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.


Lemma cells_above_lower {F}(s:state 64 F) b1 b2(live:word 64->Prop) kinds:b1<=b2 ->path_cells_above s b2 live kinds ->path_cells_above s b1 live kinds.
Proof. intros Le Ab n In Pb key len K L a A;pose proof(Ab n In Pb key len K L a A);lia. Qed.
End Qz1277.

Module Qz1278.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd1 Qzae Qzb2 Qzaf Qz9b Qzc54 Qzc67 Qzca Qzcc Qzb0 Qz96 Qz8e5 Qzd Qzb Qz1e Qz8e9 Qz8af Qz8f0 Qzc16 Qz3c6 Qz434 Qz22 Qz8a Qz197 Qz12c Qz1a0 Qz392 Qzf Qz2c0.
Import Parameters.
Import Qzd1 Qze5 Qzc64 Qzc53 Qzc65 Qzc52 Qzc51 Qz96 Qz1e Qz434 Qzb Qzb0 Qz99.
Import Qzc68 Qzc69 Qz126c Qz125d Qz126d Qzb6a.
Import Qz1272 Qz91e Qz891 Qz8aa Qz1270 Qz327 Qz398 Qzc6 Qz1273 Qz1053 Qz545 Qz856 Qz854.
Import Qzc6d Qzcf Qzcb Qz1275 Qz1276 Qz1274.
Import Qz1277 Qz923 Qz91d.
Open Scope N_scope.
Local Opaque evaluate.
(* Key slices of the active extension records: an extension record keeps its key pointer at +64 and its length at
   +72; the slice is empty or a nibble slice below the floor, disjoint from the live node cells. *)
Fixpoint record_paths {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(floor:N)(live:word 64->Prop) kinds:Prop:=
match frames with []=>True |f::rest=>
(f=ExtensionFrame ->exists key len,memory s(top+n2w 64)%w=panSem.Word key /\memory s(top+n2w 72)%w=panSem.Word len /\
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds)) /\
record_paths s(theWord(memory s top))rest floor live kinds end.
Lemma slice_survives {F}(s t:state 64 F)(hp next key len:word 64) live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(len=n2w 0 \/nibble_slice s key len(w2n hp)) ->disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Al Grow D Be Old Fresh Same Sl Dj;pose proof(w2n_lt hp)as HL;split.
- destruct Sl as[Z|(Kf & Pre)];[now left|right].
split;[lia|].
apply(nibble_prefix_frame s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m & Im & Lo & Hi).
destruct(Fresh m Im)as[Om|Nm].
+ apply(Dj x Cx);exists m;split;[exact Om|rewrite <-(Same m Om);lia].
+ destruct Cx as(i & I & ->).
destruct Sl as[Z|(Kf & _)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite byte_align_w2n in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
Lemma record_paths_survive {F}(s t:state 64 F)(hp next:word 64) lo top frames live kinds more ks:
witness_chain(memory s)lo scratchEnd top frames ->
record_paths s top frames(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames(w2n next)more ks.
Proof.
intros Ch RP Al Grow D Be Old Fresh Same Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RP as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key & len & P & L & Sl & Dj).
destruct(slice_survives s t hp next key len live kinds more ks Al Grow D Be Old Fresh Same Sl Dj)as(Sl' & Dj').
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact Sl'|exact Dj']]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
(* The extension built on resume takes its key pointer and length from the record's +64/+72. *)
Theorem ext_resume_keys {F}(s t:state 64 F) hp fp sp top child lo hi kinds live key len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
evaluate(resume_extension,s)=(None,t) ->
memory t(hp+n2w 32)%w=panSem.Word key /\memory t(hp+n2w 40)%w=panSem.Word len.
Proof.
intros M Arena Order Top Child Live Forest K64 K72 Run.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
assert(TS:has_word start top_key top).
{ unfold start;exact(bind_other s (strlit "ck") ck top_key top ltac:(discriminate) Top). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(load_scalar_word start(increment top_key(n2w 64))(top+n2w 64)%w _(increment_eval start top_key top(n2w 64)TS)P)as(nib & -> & Pn).
destruct(load_scalar_word start(increment top_key(n2w 72))(top+n2w 72)%w _(increment_eval start top_key top(n2w 72)TS)Q)as(nl & -> & Qn).
change(memory s(top+n2w 64)%w=panSem.Word nib)in Pn;change(memory s(top+n2w 72)%w=panSem.Word nl)in Qn.
rewrite K64 in Pn;injection Pn as <-;rewrite K72 in Qn;injection Qn as <-.
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord key;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")key).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp key len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & Lim & _ & Keep) & Allocated).
destruct(new_extension_fields callee alloc key len child(ValWord hp)(proj1 M)Nib Len Ch Call)
as(q & Eq & _ & F32 & F40 & _).
injection Eq as <-.
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi(extended_kind kinds hp extension_block)(fun n=>live n \/n=hp) Ex T (or_intror eq_refl) Allocated Finish)as(_ & _ & Bound).
pose proof(w2n_lt(heap_next hp(n2w 56))).
change(memory y(hp+n2w 32)%w=panSem.Word key /\memory y(hp+n2w 40)%w=panSem.Word len).
split;rewrite Bound;
first[exact F32|exact F40|intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia].
Qed.
(* Extension resume: the old path nodes survive, the new extension takes the head record's key slice, and the
   remaining records keep theirs at the new floor. *)
Theorem ext_state_paths {F}(s t:state 64 F)(hp fp sp top child:word 64) lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(ExtensionFrame::rest)(w2n hp)live kinds ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
separated_graph_paths t(w2n next)more ks /\record_paths t(theWord(memory s top))rest(w2n next)more ks /\
(forall L,path_cells_above s L live kinds ->record_above s top(ExtensionFrame::rest)L ->
path_cells_above t L more ks /\record_above t(theWord(memory s top))rest L).
Proof.
intros M Arena Order Top Child Live Chain Forest Paths Recs Run next ks more.
pose proof Order as(HBase & _ & _ & _ & _ & HAl & _).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept & _ & _).
pose proof Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(_ & Above).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
destruct Recs as(Head & RecRest);destruct(Head eq_refl)as(key & len & K64 & K72 & Sl & Dj).
destruct(ext_resume_keys s t hp fp sp top child lo hi kinds live key len
M Arena Order Top Child Live Forest K64 K72 Run)as(N32 & N40).
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(Rise:w2n hp<=w2n next)by(pose proof(proj1(proj1 New)hp(or_intror eq_refl));unfold next;lia).
assert(Fresh:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
split;[|split].
- intros n[In| ->]Pb.
+ exact(old_paths_survive s t hp next live kinds more ks Paths(proj1 Forest)HAl Rise Dom Endian Kept Fresh OldKinds n In Pb).
+ destruct(slice_survives s t hp next key len live kinds more ks HAl Rise Dom Endian Kept Fresh OldKinds Sl Dj)as(Sl' & Dj').
exists key,len;split;[exact N32|split;[exact N40|split;[exact Sl'|exact Dj']]].
- rewrite Link;cbn[theWord];rewrite Link in RecRest;cbn[theWord]in RecRest.
apply(record_paths_survive s t hp next(w2n top+88)saved rest live kinds more ks Tail RecRest HAl Rise Dom Endian Kept Fresh OldKinds).
intros a A _ _ _;apply Above;lia.
- intros L Ab RA;destruct RA as(RH & RR);split.
+ intros n[In| ->]Pb kx lx Kx Lx ax Ax.
* exact(old_cells_survive s t hp L live kinds ks Ab(proj1 Forest)Kept OldKinds n In Pb kx lx Kx Lx ax Ax).
* rewrite N32 in Kx;injection Kx as <-;rewrite N40 in Lx;injection Lx as <-;exact(RH eq_refl key len K64 K72 ax Ax).
+ rewrite Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
exact(record_above_keep s t(w2n top+88)saved rest L Tail RR(fun a A _ _ _=>ltac:(apply Above;lia))).
Qed.
(* Writes confined to live node cells or to the area above the floor keep the slices below the floor. *)
Lemma slice_writes {F}(s t:state 64 F)(key len:word 64) floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(len=n2w 0 \/nibble_slice s key len floor) ->disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
len=n2w 0 \/nibble_slice t key len floor.
Proof.
intros Cap D Be W[Z|(Fit & Bytes)]Dj;[now left|right].
set(writes:=fun a=>memory t a<>memory s a).
assert(Within:writes_within writes(memory s)(memory t)).
{ intros a Na;destruct(decide(memory t a=memory s a))as[E|E];[exact E|exfalso;exact(Na E)]. }
assert(Sep:disjoint_cells(nibble_cells key(w2n len))writes).
{ intros a C Wa;destruct(W a Wa)as[L|Hi];[exact(Dj a C L)|pose proof(nibble_cells_below key len floor a Fit Cap C);lia]. }
pose proof(heap_frame(nibble_assertion(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Within Sep Bytes)as Framed.
split;[exact Fit|].
intros i In;destruct(Framed i In)as(w & Word & Small);exists w;split;[unfold loaded_byte;rewrite D,Be;exact Word|exact Small].
Qed.
Lemma paths_writes {F}(s t:state 64 F) floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
separated_graph_paths s floor live kinds ->separated_graph_paths t floor live kinds.
Proof.
intros Cap D Be W H Sep n In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj);destruct(H n In Pb)as(H32 & H40).
exists key,len;rewrite H32,H40;split;[exact P|split;[exact L|split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
Qed.
Lemma record_paths_writes {F}(s t:state 64 F) lo top frames floor live kinds:
witness_chain(memory s)lo scratchEnd top frames ->floor<dimword 64 ->
record_paths s top frames floor live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames floor live kinds.
Proof.
intros Ch Cap RP D Be W Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RP as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key & len & P & L & Sl & Dj).
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
(* The hash entry writes only cache words at +24 of live nodes. *)
Lemma hash_writes_cells {F}(s e:state 64 F)(hp:word 64) live kinds:trie_blocks(w2n hp)live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->
(forall a,memory e a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a) /\
(forall n,live n ->path_block(kinds n) ->memory e(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory e(n+n2w 40)%w=memory s(n+n2w 40)%w).
Proof.
intros Blocks W;pose proof(w2n_lt hp)as HpL;split.
- intros a Ch;destruct(W a Ch)as(m & Im & ->);left;exists m;split;[exact Im|].
pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));rewrite frame_slot_offset by lia;lia.
- assert(Keep:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m & Im & Eq);destruct(decide(n=m))as[->|Ne].
+ pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(trie_minimum_block(kinds m));lia) Eq). }
intros n In Pb;assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Keep;first[exact In|lia].
Qed.
Local Lemma chain_unique_local m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ & _);cbn in A;contradiction.
- destruct A as(NZ & _);cbn in B;contradiction.
- destruct A as(_ & _ & _ & Ff & prev & L & Ta);destruct B as(_ & _ & _ & Fg & prev' & L' & Tb).
rewrite L in L';injection L' as <-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_ & T2 & _);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_ & T2 & _);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii & _ & Ci);destruct Fg as(Ij & _ & Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
(* Branch resume: the writes stay in the branch's slot/value/cache words, the area above the heap pointer, and the
   head record's cursor cells, so path headers, slices and record key slices are kept. *)
Theorem branch_state_paths {F}(s t:state 64 F)(hp fp sp top child:word 64) lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
hi<=w2n hp ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(BranchFrame slot::rest)(w2n hp)live kinds ->
evaluate(resume_branch,s)=(None,t) ->
separated_graph_paths t(w2n hp)live kinds /\
(forall L,path_cells_above s L live kinds ->path_cells_above t L live kinds) /\
(forall parent frames,has_word t top_key parent ->witness_chain(memory t)(w2n sp)scratchEnd parent frames ->
record_paths t parent frames(w2n hp)live kinds /\
forall L,record_above s top(BranchFrame slot::rest)L ->record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Hi Paths RecP Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
pose proof Fields as(Index & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
pose proof(w2n_lt hp)as HpL.
destruct(branch_resume_len s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(_ & Parent & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
pose proof(proj1(proj1 Forest)branch Branch)as BFit;rewrite Kind in BFit;cbn[trie_block_bytes]in BFit.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply frame_slot_offset;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Sl:w2n(slot_address branch slot)=w2n branch+32+slot*8)by(unfold slot_address;rewrite Bo by lia;lia).
assert(Ex:forall a,memory t a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a).
{ intros a Ch;destruct(N.lt_ge_cases(w2n a)(w2n hp))as[Lt|Ge];[|now right].
destruct(decide(a=slot_address branch slot))as[->|Ns].
- left;exists branch;split;[exact Branch|rewrite Kind,Sl;cbn[trie_block_bytes];lia].
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))as[(off & Off & ->)|Out].
+ left;exists branch;split;[exact Branch|].
rewrite Kind;cbn[trie_block_bytes];rewrite Bo by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+ exfalso;apply Ch,Keep;[left;exact Lt|intros off Off E;apply Out;exists off;auto|exact Ns| |];
intros ->;rewrite To in Lt by lia;lia. }
assert(Other:forall n o,live n ->n<>branch ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1(proj1 Forest)n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)(proj1 Forest)In Branch Ne Fit ltac:(rewrite Kind;cbn[trie_block_bytes];lia))| |].
- intros off Off;apply(block_words_differ hp n branch live kinds o off(proj1 Forest)In Branch Ne Fit).
rewrite Kind;cbn[trie_block_bytes];destruct Off as[->|[->|[->| ->]]];lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia. }
assert(Hd:forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w).
{ intros n In Pb;assert(Ne:n<>branch)by(intros ->;rewrite Kind in Pb;destruct Pb as[E|E];discriminate E).
assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Other;first[exact In|exact Ne|lia]. }
split;[exact(paths_writes s t(w2n hp)live kinds HpL Dom Endian Ex Hd Paths)|].
split;[intros L Ab n In Pb kx lx Kx Lx ax Ax;rewrite(proj1(Hd n In Pb))in Kx;rewrite(proj2(Hd n In Pb))in Lx;exact(Ab n In Pb kx lx Kx Lx ax Ax)|].
assert(KeepR:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
assert(RT:record_paths t top(BranchFrame slot::rest)(w2n hp)live kinds).
{ apply(record_paths_writes s t(w2n sp)top(BranchFrame slot::rest)(w2n hp)live kinds Chain HpL RecP Dom Endian Ex).
intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
destruct RT as(_ & RT).
assert(LinkT:memory t top=panSem.Word saved).
{ rewrite Keep;[exact Link|right;exact Low| |intros E;apply(f_equal w2n)in E;rewrite Sl in E;lia| |];
[intros off Off E;apply(f_equal w2n)in E;rewrite Bo in E by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia|
intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia..]. }
rewrite LinkT in RT;cbn[theWord]in RT.
assert(RAT:forall L,record_above s top(BranchFrame slot::rest)L ->record_above t saved rest L).
{ intros L RA;destruct(record_above_keep s t(w2n sp)top _ L Chain RA KeepR)as(_ & R2);rewrite LinkT in R2;exact R2. }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent0 & frames0 & mode & P & _ & _ & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
intros parent frames Pt Ct.
assert(PE:parent=parent0)by(unfold has_word in Pt,P;rewrite P in Pt;injection Pt as E;exact(eq_sym E)).
subst parent;rewrite(chain_unique_local _ _ _ _ _ _ _ Ct Current).
assert(PS:parent0=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
destruct Cases as[(Small & _ & -> & ->)|(Last & _ & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in PS;subst parent0.
split;[cbn[record_paths];split;[intro E;discriminate E|rewrite LinkT;exact RT]|].
intros L RA;cbn[record_above];split;[intro E;discriminate E|rewrite LinkT;exact(RAT L RA)].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in PS;subst parent0;exact(conj RT RAT).
Qed.
End Qz1278.

Module Qz1279.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.

Import Qz99 Qz2c1.
Import Qz8ea Qz125e Qz125f Qz1053 Qz126d Qzb6a Qzb6e Qz8e9 Qz730 Qz706 Qz3ed Qz9b Qz434 Qz44f Qzbc3 Qz1a0 Qz3d4.
(* A2, first leaf mutation over the actual witness setter predicate: invalidating a live node's caches and
   replacing a live leaf's payload by the setter value keep witness_memory (graph, disjoint values against the
   live blocks, caches, edges, handle/value separation). *)
Lemma node_field_keep(hp n:word 64) live kinds (os:list N)(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=trie_block_bytes(kinds n)) ->
(forall a,m' a<>m a ->exists o,List.In o os /\a=(n+n2w o)%w) ->
forall k o,live k ->o+8<=trie_block_bytes(kinds k) ->(k<>n \/~List.In o os) ->m'(k+n2w o)%w=m(k+n2w o)%w.
Proof.
intros Blocks In Os W k o Ik Fit Out.
destruct(decide(m'(k+n2w o)%w=m(k+n2w o)%w))as[E|Ch];[exact E|exfalso].
destruct(W _ Ch)as(o' & I' & Eq).
pose proof(Os o' I')as F';pose proof(w2n_lt hp);pose proof(proj1 Blocks n In);pose proof(proj1 Blocks k Ik).
destruct(decide(k=n))as[->|Ne].
- apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia.
destruct Out as[Ne|No];[exact(Ne eq_refl)|apply No;replace o with o' by lia;exact I'].
- exact(block_words_differ hp k n live kinds o o' Blocks Ik In Ne Fit F' Eq).
Qed.
(* Every structural, value, cache and edge word of a live node is a word at an offset in its block. *)
Lemma structural_offset kinds live a:structural_cell kinds live a ->
exists k o,live k /\a=(k+n2w o)%w /\o+8<=trie_block_bytes(kinds k) /\(o=0 \/(kinds k=extension_block /\o=48) \/(kinds k=branch_block /\32<=o)).
Proof.
intros(k & Ik & Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(trie_minimum_block(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+ exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;left;auto]]].
+ destruct Edge as(i & Ii & ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;right;split;[reflexivity|lia]]]].
Qed.
(* Cache invalidation: +8/+16/+24 of a live node become 0. *)
Theorem witness_memory_invalidate h hp kinds live n(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(List.In a[(n+n2w 8)%w;(n+n2w 16)%w;(n+n2w 24)%w]) then panSem.Word(n2w 0) else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[8;16;24] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Os:forall o,List.In o[8;16;24] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;pose proof(trie_minimum_block(kinds n));destruct Io as[<-|[<-|[<-|[]]]];lia).
pose proof(node_field_keep hp n live kinds[8;16;24]m m' Blocks In Os W)as Field.
assert(Kf:forall k o,live k ->o+8<=trie_block_bytes(kinds k) ->(o=0 \/32<=o) ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros k o Ik Fit O;apply Field;[exact Ik|exact Fit|right;intros[<-|[<-|[<-|[]]]];lia]. }
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Kf;[exact Ik|exact Fit|destruct O as[->|[(_ & ->)|(_ & O)]];lia].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Kf;[exact Ik|exact Fit|destruct O as[(_ & O)|(_ & O)];lia].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];change(w2n(n2w 0:word 64))with 0;lia|].
exfalso;apply No;right;left;reflexivity.
+ rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ rewrite Kf;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|lia].
+ intros i I;unfold slot_at,slot_address;rewrite Kf;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|lia].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(O:48<=off)by(destruct(kinds k);cbn in Key;try discriminate;injection Key as <-;lia).
rewrite !Kf by(first[exact Ik|lia]);exact(A k off Ik Key).
Qed.
(* Payload replacement of a live leaf by a setter value. *)
Theorem witness_memory_leaf_payload h hp kinds live n ptr len(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=leaf_block ->holds(witness_memory h hp kinds live)m ->
setter_value hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 56)%w) then panSem.Word len else if decide(a=(n+n2w 48)%w) then panSem.Word ptr else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn((G & V & C & E & B) & A)(Rg & Apart) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48;56] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 56)%w))as[->|_];[exists 56;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 48)%w))as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48;56] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[<-|[]]];lia).
pose proof(node_field_keep hp n live kinds[48;56]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn in NF;pose proof(w2n_lt hp)as HpL.
assert(N48:m'(n+n2w 48)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E56|_];[apply(f_equal w2n)in E56;rewrite !frame_slot_offset in E56 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N56:m'(n+n2w(48+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K & _)|(K & _)]];[cbn;lia|rewrite Kn in K;discriminate K|rewrite Kn in K;discriminate K].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1 & D2 & Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N48,N56;exact Rg.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;cbn;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros i I;unfold slot_at,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N48,N56;cbn[theWord];exact Apart.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
(* The witness setter predicate with its witnesses named. *)
Definition witness_setter_at {F}(s:state 64 F) h ptr len hp out sec live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec /\setter_value hp h kinds live ptr len.


Lemma witness_setter_at_transfer {F}(s t:state 64 F) h ptr len hp out sec live kinds:
witness_setter_at s h ptr len hp out sec live kinds ->globals t=globals s ->
holds(witness_memory h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
witness_setter_at t h ptr len hp out sec live kinds.
Proof.
intros(P & O & R & K & Kn & Ap & B & Fl & _ & Sec & V) G Mem H8.
unfold witness_setter_at,heap_ptr_at in *;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem(conj Sec V)))))))))).
Qed.
(* The handle's second word is not a word of a live node. *)
Lemma handle_word_apart(h hp n:word 64) kinds live o:
trie_blocks(w2n hp)live kinds ->live n ->(w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) ->
w2n h+16<=w2n hp ->o+8<=trie_block_bytes(kinds n) ->(h+n2w 8)%w<>(n+n2w o)%w.
Proof.
intros Blocks In Ap Room Fit E;pose proof(proj1 Blocks n In);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
Qed.
(* node_invalidate on a live node keeps the witness setter predicate with the same witnesses. *)
Theorem witness_setter_invalidate {F}(s t:state 64 F) h ptr len hp out sec live kinds n:
code s=guest_table ->witness_setter_at s h ptr len hp out sec live kinds ->live n ->has_word s(strlit "node")n ->
evaluate(invalidate_site,s)=(None,t) ->witness_setter_at t h ptr len hp out sec live kinds.
Proof.
intros C St In N Run;pose proof St as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
destruct(invalidate_call_words s t n C N Run)as(G & W).
apply(witness_setter_at_transfer s t h ptr len hp out sec live kinds St G).
- exact(witness_memory_invalidate h hp kinds live n(memory s)(memory t)Blocks In Mem W).
- rewrite W;destruct(decide _)as[I|_];[exfalso|reflexivity].
pose proof(trie_minimum_block(kinds n)).
destruct I as[E|[E|[E|[]]]];
[refine(handle_word_apart h hp n kinds live 8 Blocks In(Ap n In)Room _(eq_sym E))|
refine(handle_word_apart h hp n kinds live 16 Blocks In(Ap n In)Room _(eq_sym E))|
refine(handle_word_apart h hp n kinds live 24 Blocks In(Ap n In)Room _(eq_sym E))];lia.
Qed.
(* The matched-key leaf update: the setter value replaces the leaf payload, and the leaf is the returned root. *)
Theorem witness_setter_matched_leaf {F}(s t:state 64 F) h ptr len hp out sec live kinds n ret:
witness_setter_at s h ptr len hp out sec live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\witness_setter_at t h ptr len hp out sec live kinds /\witness_returned_root t h n.
Proof.
intros St In K N P L E;pose proof St as(Ptr & Hash & Room & Low & Above & Ap & Blocks & Fl & Mem & Sec & V).
unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
assert(Mv:holds(witness_memory h hp kinds live)(memory v)).
{ apply(witness_memory_leaf_payload h hp kinds live n ptr len(memory s)(memory v)Blocks In K Mem V).
intros a;rewrite S2,S1;reflexivity. }
assert(H8:memory v(h+n2w 8)%w=memory s(h+n2w 8)%w).
{ pose proof(proj1 Blocks n In)as NF;rewrite K in NF;cbn[trie_block_bytes]in NF.
rewrite S2,S1;destruct(decide _)as[E56|_];[exfalso;exact(handle_word_apart h hp n kinds live 56 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[trie_block_bytes];lia)E56)|].
destruct(decide _)as[E48|_];[exfalso;exact(handle_word_apart h hp n kinds live 48 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[trie_block_bytes];lia)E48)|reflexivity]. }
assert(Sv:witness_setter_at v h ptr len hp out sec live kinds)
by exact(witness_setter_at_transfer s v h ptr len hp out sec live kinds St(eq_trans G2 G1)Mv H8).
split;[reflexivity|split;[exact Sv|]].
pose proof Sv as(Ptr' & Hash' & _ & _ & _ & _ & _ & _ & Mem' & Sec' & _).
exists hp,out,sec,live,kinds;exact(conj Ptr'(conj Hash'(conj Room(conj Low(conj Above(conj Ap(conj Blocks(conj Fl(conj Mem'(conj Sec'(or_intror In))))))))))).
Qed.
End Qz1279.

Module Qz127a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.

Import Qz99 Qz2c1.
Import Qz8ea Qz125e Qz125f Qz1053 Qz126d Qzb6a Qzb6e Qz8e9 Qz730 Qz706 Qz3ed Qz9b Qz434 Qz44f Qzbc3 Qz1a0 Qz3d4.
Import Qz1279 Qzb48.
(* Witness split rows, heap level: setter values survive pool growth, live payloads are setter values, and a
   fresh branch's payload and slot stores keep witness_memory. *)
Lemma setter_value_grow(hp hp' h:word 64) kinds ks live more p l:
setter_value hp h kinds live p l ->w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
setter_value hp' h ks more p l.
Proof.
intros((Ln & Rg) & Ap) G Fresh Same;split;[split;[exact Ln|]|exact Ap].
intros Pos;destruct(Rg Pos)as(D & Sp & En & Dj);split;[exact D|split;[exact Sp|split;[lia|]]].
intros n Mn;destruct(Fresh n Mn)as[In|Up];[rewrite(Same n In);exact(Dj n In)|left;lia].
Qed.
Lemma pool_value_setter h hp kinds live m n off:
holds(witness_memory h hp kinds live)m ->live n ->trie_value_offset(kinds n)=Some off ->
setter_value hp h kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w)).
Proof.
intros((_ & V & _) & A) In Key;destruct(V n off In Key)as(_ & _ & Rg);split;[exact Rg|exact(A n off In Key)].
Qed.
Lemma structural_offset_exact kinds live a:structural_cell kinds live a ->
exists k o,live k /\a=(k+n2w o)%w /\o+8<=trie_block_bytes(kinds k) /\
(o=0 \/(kinds k=extension_block /\o=48) \/(kinds k=branch_block /\exists i,i<16 /\o=32+i*8)).
Proof.
intros(k & Ik & Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(trie_minimum_block(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+ exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;left;auto]]].
+ destruct Edge as(i & Ii & ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;right;split;[reflexivity|exists i;auto]]]].
Qed.
(* Terminal payload of a live branch: +160/+168 take a setter value. *)
Theorem witness_memory_branch_payload h hp kinds live n ptr len(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=branch_block ->holds(witness_memory h hp kinds live)m ->
setter_value hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 168)%w) then panSem.Word len else if decide(a=(n+n2w 160)%w) then panSem.Word ptr else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn((G & V & C & E & B) & A)(Rg & Apart) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[160;168] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 168)%w))as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 160)%w))as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[160;168] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[<-|[]]];lia).
pose proof(node_field_keep hp n live kinds[160;168]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(N160:m'(n+n2w 160)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E1|_];[apply(f_equal w2n)in E1;rewrite !frame_slot_offset in E1 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N168:m'(n+n2w(160+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset_exact kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K & _)|(K & i & Ii & ->)]];[cbn;lia|rewrite Kn in K;discriminate K|intros[E1|[E1|[]]];lia].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1 & D2 & Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N160,N168;exact Rg.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros i I;unfold slot_at,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N160,N168;cbn[theWord];exact Apart.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
(* Slot store of a live branch: slot i takes a live child other than the branch. *)
Theorem witness_memory_branch_slot h hp kinds live n i c(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=branch_block ->i<16 ->live_child live c ->c<>n ->
holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(a=slot_address n i) then panSem.Word c else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn I Child Ne((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[32+i*8] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[32+i*8] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[]];lia).
pose proof(node_field_keep hp n live kinds[32+i*8]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>32+i*8 ->~List.In o[32+i*8])by(intros o O[E'|[]];lia).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag & Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(trie_minimum_block(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[stored_edges]in Ed|-*;try exact Ed.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros j J;destruct(decide(k=n))as[->|Nk].
* destruct(decide(j=i))as[->|Nj].
-- unfold slot_at;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Child|exfalso;apply No;reflexivity].
-- unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact In|rewrite Kn;cbn[trie_block_bytes];lia|right;apply Out;lia].
* unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K & _)|(_ & O)];[rewrite Kn in K;discriminate K|lia]|now left]].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros j J;destruct(decide(k=n))as[->|Nk].
* destruct(decide(j=i))as[->|Nj].
-- unfold slot_at;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Ne|exfalso;apply No;reflexivity].
-- unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact In|rewrite Kn;cbn[trie_block_bytes];lia|right;apply Out;lia].
* unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;cbn in Key;injection Key as <-;lia|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
End Qz127a.

Module Qz127b.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.

Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0.
Import Qz258 Qz8b6.

Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qz8df.

Import Qz8e0 Qz5eb Qz99 Qz2c1 Qz1d1 Qz8e3 Qz303 Qzc7 Qz1e2.
Import Qz8e6.
Import Qz8eb Qz8ec Qz8e7 Qz8ea Qz8e9.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import Qz8ec Qz8e3 Qz1053 Qz1051 Qz44f Qz434 Qzb6a Qzb48 Qzb6e Qz8ea Qz8b4 Qz424 Qz1a0 Qz3c6.
Import Qz125e Qz889 Qz309 Qz1ee Qz125d Qz318 Qzb0 Qzc4b Qz209.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alignment.
Import Qz125f Qz125e Qz1279 Qz127a Qzb0 Qz125d Qzb48 Qz8e9 Qzc4b Qz889 Qzd9 Qz88f Qz8ae Qzb6a Qz1053 Qz44f Qz434 Qz1a0 Qz126d Qzb6e Qzbc3.
(* The witness setter pool without the pending setter value. *)
Definition witness_pool_at {F}(s:state 64 F) h hp out sec live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec.
Lemma witness_setter_at_pool {F}(s:state 64 F) h ptr len hp out sec live kinds:
witness_setter_at s h ptr len hp out sec live kinds <->witness_pool_at s h hp out sec live kinds /\setter_value hp h kinds live ptr len.
Proof.
split.
- intros(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11);exact(conj(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 A10))))))))) A11).
- intros((A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10) & A11);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 A11)))))))))).
Qed.
(* A freshly allocated node with a well-formed block joins the witness pool. *)
Theorem witness_pool_fresh {F}(s t:state 64 F) h hp out sec live kinds size value k:
witness_pool_at s h hp out sec live kinds ->fresh_node s t hp size value ->
trie_block_bytes k<=size ->sourceBase<=w2n hp ->aligned 3 hp ->
memory t hp=panSem.Word(trie_block_tag k) ->stored_edges(fun x=>live x \/x=hp)k(memory t)hp ->
w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->
match k with extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->slot_at(memory t)hp i<>hp|_=>True end ->
(forall off,trie_value_offset k=Some off ->setter_value hp h kinds live(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))) ->
witness_pool_at t h(heap_next hp(n2w size))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros(Ptr & Hash & Room & Low & Above & Ap & Blocks & Fl & Mem & Sec)(-> & Size & Limit & G & Outside) Kb HBase HAl Tag Ed Cache Edge Val.
set(next:=heap_next hp(n2w size))in *;set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp k).
pose proof Mem as((Graph & Values & Caches & Edges & Bnd) & HApart).
pose proof(w2n_lt hp)as HpL;pose proof(w2n_lt next)as NL.
change(w2n heap_limit)with 2952790016 in Limit.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Outside;left;lia).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit;pose proof(Bnd n In);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(Fresh:~live hp)by(intro I;pose proof(Bnd hp I);pose proof(trie_minimum_block(kinds hp));lia).
assert(KOld:forall n,live n ->ks n=kinds n)
by(intros n In;unfold ks,extended_kind;destruct(decide(n=hp))as[->|_];[contradiction|reflexivity]).
assert(KNew:ks hp=k)by(unfold ks,extended_kind;destruct(decide _);congruence).
assert(Grow:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
assert(OldValue:forall n off,live n ->trie_value_offset(kinds n)=Some off ->
setter_value next h ks more(theWord(memory t(n+n2w off)%w))(theWord(memory t(n+n2w(off+8))%w))).
{ intros n off In Key;pose proof(value_field_room _ _ Key)as R.
rewrite !Field by(first[exact In|lia]).
exact(setter_value_grow hp next h kinds ks live more _ _(pool_value_setter h hp kinds live(memory s)n off Mem In Key)ltac:(lia)Grow KOld). }
assert(NewValue:forall off,trie_value_offset k=Some off ->
setter_value next h ks more(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))).
{ intros off Key;exact(setter_value_grow hp next h kinds ks live more _ _(Val off Key)ltac:(lia)Grow KOld). }
unfold witness_pool_at,heap_ptr_at;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[lia|split;[exact Low|]]]].
split;[intros n[In| ->];[exact(Above n In)|lia]|].
split;[intros n[In| ->];[rewrite KOld by exact In;exact(Ap n In)|right;lia]|].
split;[exact(allocate_trie_block live kinds hp(w2n next)k Blocks ltac:(lia))|].
split;[intros n[In| ->];[exact(Fl n In)|unfold key_workspace_end in Low;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia]|].
split;[|rewrite Outside;[exact Sec|left;rewrite frame_slot_offset by lia;lia]].
split;[split;[|split;[|split;[|split]]]|].
- intros n[In| ->].
+ rewrite KOld by exact In;destruct(Graph n In)as(Tg & Eo).
assert(T0:memory t n=memory s n)by(pose proof(Field n 0 In ltac:(pose proof(trie_minimum_block(kinds n));lia))as X;rewrite(proj1 WORD_ADD_0 n)in X;exact X).
rewrite T0;split;[exact Tg|].
destruct(kinds n)eqn:K;cbn[stored_edges]in Eo|-*;try exact Logic.I.
* rewrite Field;[|exact In|rewrite K;cbn[trie_block_bytes];lia].
destruct Eo as[Z|I];[now left|right;left;exact I].
* intros i I;unfold slot_at,slot_address;rewrite Field;[|exact In|rewrite K;cbn[trie_block_bytes];lia].
destruct(Eo i I)as[Z|J];[now left|right;left;exact J].
+ rewrite KNew,Tag;cbn[theWord];split;[reflexivity|exact Ed].
- intros n off[In| ->]Key.
+ rewrite KOld in Key by exact In;destruct(Values n off In Key)as(D1 & D2 & _).
pose proof(value_field_room _ _ Key)as R.
split;[exact D1|split;[exact D2|exact(proj1(OldValue n off In Key))]].
+ rewrite KNew in Key;pose proof(value_field_room _ _ Key)as R.
assert(O8:off mod 8=0)by(destruct k;cbn in Key;try discriminate;injection Key as <-;reflexivity).
split;[apply fresh_word_domain;[exact HBase|exact O8|change scratchStart with 2952790016;lia|exact HAl]|].
split;[apply fresh_word_domain;[exact HBase|rewrite N.add_mod by discriminate;rewrite O8;reflexivity|change scratchStart with 2952790016;lia|exact HAl]|].
exact(proj1(NewValue off Key)).
- intros n[In| ->].
+ destruct(Caches n In)as(Al & Dm & Ln);split;[exact Al|split;[exact Dm|rewrite Field by(first[exact In|pose proof(trie_minimum_block(kinds n));lia]);exact Ln]].
+ split;[exact HAl|split;[apply fresh_cache_domain;[exact HBase|change scratchStart with 2952790016;pose proof(trie_minimum_block k);lia|exact HAl]|exact Cache]].
- intros n[In| ->].
+ pose proof(Edges n In)as En;rewrite KOld by exact In;destruct(kinds n)eqn:K;try exact En.
* rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact En.
* intros i I;unfold slot_at,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact(En i I).
+ rewrite KNew;exact Edge.
- intros n[In| ->];[rewrite KOld by exact In;pose proof(Bnd n In);lia|rewrite KNew;lia].
- intros n off[In| ->]Key.
+ rewrite KOld in Key by exact In;exact(proj2(OldValue n off In Key)).
+ rewrite KNew in Key;exact(proj2(NewValue off Key)).
Qed.
(* node_new_leaf with any setter value (the old leaf's payload or the inserted value). *)
Theorem witness_pool_new_leaf {F}(start s t:state 64 F) h hp out sec live kinds nib nlen vp vl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
witness_pool_at s h hp out sec live kinds ->setter_value hp h kinds live vp vl ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
witness_pool_at t h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(leaf_fresh s t hp ret C Ptr HLim Sc E) as Fresh.
destruct(allocated_trie_leaf_values s t hp nib nlen vp vl ret C Ptr Ni Nl Vp Vn E)as(Tag & P48 & L56).
assert(Ms:mapped s)by(split;[exact C|rewrite(reached_domain _ _ _ _ At);exact(proj2 M)]).
destruct(allocated_leaf_cache s t hp nib nlen vp vl ret Ms Ptr HLim Ni Nl Vp Vn E)as(C16 & _).
pose proof Fresh as(Ret & _ & _ & G & Outside).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(witness_pool_fresh s t h hp out sec live kinds 64 ret leaf_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag|exact Logic.I|rewrite C16;cbn;lia|exact Logic.I|].
intros off Key;cbn in Key;injection Key as <-;change(48+8)with 56;rewrite P48,L56;cbn[theWord];exact V.
Qed.
(* node_new_branch: empty slots, empty payload, null cache. *)
Theorem witness_pool_new_branch {F}(start s t:state 64 F) h hp out sec live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_branch)s ->
witness_pool_at s h hp out sec live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 176))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\(forall i,i<16 ->slot_at(memory t)hp i=n2w 0) /\
witness_pool_at t h(heap_next hp(n2w 176))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M B At Pool E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(branch_fresh s t hp ret C Ptr HLim HAl E) as Fresh.
destruct(new_branch_fields s t hp ret C Ptr HLim HAl E)as(Tag & Zero).
pose proof Fresh as(Ret & _ & _ & G & Outside).
assert(Slots:forall i,i<16 ->slot_at(memory t)hp i=n2w 0).
{ intros i I;unfold slot_at,slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Zero by lia;reflexivity. }
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|split;[exact Slots|]]]].
apply(witness_pool_fresh s t h hp out sec live kinds 176 ret branch_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |replace 16 with(8*2)by lia;rewrite Zero by lia;cbn;lia| |].
- intros i I;rewrite Slots by exact I;now left.
- intros i I;rewrite Slots by exact I;intro E1;exact(Nz(eq_sym E1)).
- intros off Key;cbn in Key;injection Key as <-.
replace 160 with(8*20)by lia;replace(8*20+8)with(8*21)by lia;rewrite !Zero by lia;cbn[theWord].
split;[split;[cbn;lia|intro P;discriminate P]|intro P;discriminate P].
Qed.
End Qz127b.

Module Qz127c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import alignment.
Import Qz125f Qz125e Qz1279 Qz127a Qz127b Qz1053 Qzb48 Qz44f Qz434 Qz1a0 Qzb6a Qz126d Qz22.
Lemma witness_pool_transfer {F}(s t:state 64 F) h hp out sec live kinds:
witness_pool_at s h hp out sec live kinds ->globals t=globals s ->
holds(witness_memory h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
witness_pool_at t h hp out sec live kinds.
Proof.
intros(P & O & R & K & Kn & Ap & B & Fl & _ & Sec) G Mem H8.
unfold witness_pool_at,heap_ptr_at in *;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem Sec))))))))).
Qed.
Definition witness_split_input {F}(s:state 64 F)(h kb hp:word 64) live kinds k l v vl:=exists key len vp vn,
has_word s k key /\has_word s l len /\has_word s v vp /\has_word s vl vn /\setter_value hp h kinds live vp vn /\
(len<>n2w 0 ->exists i,i<16 /\w2n(byte_align key)<w2n kb /\eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
Lemma witness_split_input_transport {F}(s t:state 64 F)(h kb hp hp':word 64) live kinds more ks k l v vl:
witness_split_input s h kb hp live kinds k l v vl ->
(forall name w,List.In name[k;l;v;vl] ->has_word s name w ->has_word t name w) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a<w2n kb ->memory t a=memory s a) ->
w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
witness_split_input t h kb hp' more ks k l v vl.
Proof.
intros(key & len & vp & vn & K & L & Vp & Vn & V & Key) Loc D Be Mem G Grow Same.
exists key,len,vp,vn;split;[apply Loc;[cbn;tauto|exact K]|split;[apply Loc;[cbn;tauto|exact L]|split;[apply Loc;[cbn;tauto|exact Vp]|split;[apply Loc;[cbn;tauto|exact Vn]|]]]].
split;[exact(setter_value_grow hp hp' h kinds ks live more vp vn V G Grow Same)|].
intros Z;destruct(Key Z)as(i & I & Lo & Byte);exists i;split;[exact I|split;[exact Lo|]].
rewrite(keep_split_byte s t key D Be);[exact Byte|apply Mem;exact Lo].
Qed.
(* Terminal step: the branch payload takes the pending setter value. *)
Theorem witness_terminal_store {F}(s t:state 64 F) h hp out sec live kinds node v vl vp vn:
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s v vp ->has_word s vl vn ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\
(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros Pool In Kn V N Vp Vn Run;pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
unfold terminal_stores in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & W2).
destruct(header_store s u (strlit "br") node 160 (Var Local v) vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "br")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u vl vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u t (strlit "br") node 168 (Var Local vl) vn Nu Vu W2) as(Lt & Gt & S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp).
assert(MemT:forall a,memory t a=if decide(a=(node+n2w 168)%w) then panSem.Word vn else if decide(a=(node+n2w 160)%w) then panSem.Word vp else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
split;[|split;[rewrite Lt,Lu;reflexivity|split;[exact D|split;[exact Be|]]]].
- apply(witness_pool_transfer s t h hp out sec live kinds Pool(eq_trans Gt Gu)).
+ exact(witness_memory_branch_payload h hp kinds live node vp vn(memory s)(memory t)Blocks In Kn Mem V MemT).
+ rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|reflexivity].
- intros a A;rewrite MemT;destruct(decide _)as[->|_];[rewrite frame_slot_offset in A by lia;lia|].
destruct(decide _)as[->|_];[rewrite frame_slot_offset in A by lia;lia|reflexivity].
Qed.
(* Attach step: a fresh leaf with the pending setter value goes into the slot selected by the first key nibble. *)
Theorem witness_split_attach {F}(start s t:state 64 F) h hp out sec live kinds node lf k l v vl key len vp vn i:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(split_attach lf k l v vl)s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s k key ->has_word s l len ->has_word s v vp ->has_word s vl vn ->
lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->
eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->
witness_pool_at t h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) /\
locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Run.
pose proof(normal_bind_clock _ _ _ _ _ _ _ Run)as Ck.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & ret & z & u & Args & Look & Alloc & Write & ->).
assert(Enter:Qz1d0.entry_call s(strlit "node_new_leaf")(split_leaf_args k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Hc:has_word callee(strlit "nib")(key+n2w 1)%w /\has_word callee(strlit "nlen")(len-n2w 1)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> & G & Below & Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:has_word entry(strlit "br")node)by(unfold entry;apply bind_other;[congruence|exact Br]).
assert(Kk:has_word entry k key)by(unfold entry;apply bind_other;[congruence|exact K]).
assert(Leaf:has_word entry lf hp)by apply bind_same.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(keep_split_byte s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(split_slot_address entry _ _ node key i Nb Kk KeyByte) as Addr.
destruct(stored_word _ _ _ (Var Local lf) _ _ Addr Leaf Write) as (_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Write) as (Loc & Gl).
set(next:=heap_next hp(n2w 64))in *;set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp leaf_block).
assert(KsN:ks node=branch_block).
{ unfold ks,extended_kind;destruct(decide(node=hp))as[->|_];[lia|exact Kn]. }
assert(Sl:w2n(slot_address node i)=w2n node+32+i*8)by(unfold slot_address;rewrite frame_slot_offset by lia;lia).
pose proof Pool' as(_ & _ & Room' & _ & _ & Ap' & Blocks' & _ & Mem' & _).
assert(MemU:holds(witness_memory h next ks more)(memory u)).
{ apply(witness_memory_branch_slot h next ks more node i hp(memory entry)(memory u)Blocks'(or_introl In)KsN I(or_intror(or_intror eq_refl)));
[intro E;subst node;lia|exact Mem'|].
intros a;destruct(decide _)as[->|Ne];[exact Cell|exact(Away a Ne)]. }
assert(PoolU:witness_pool_at u h next out sec more ks).
{ apply(witness_pool_transfer entry u h next out sec more ks Pool' Gl MemU).
apply Away;unfold slot_address;intro E;apply(handle_word_apart h next node ks more(32+i*8)Blocks'(or_introl In)(Ap' node(or_introl In))Room');
[rewrite KsN;cbn[trie_block_bytes];lia|exact E]. }
split;[exact PoolU|split;[|split;[exact DomR|split;[exact BeR|]]]].
- unfold leave_local;cbn [locals set_locals];rewrite Loc;unfold entry;cbn [set_var set_locals locals];apply restore_single.
- intros a A;change(memory u a=memory s a);rewrite Away;[apply Below;lia|intro E;rewrite E,Sl in A;lia].
Qed.
(* One split step: the terminal payload when the remaining key is empty, otherwise an attached leaf. *)


(* _create_branch_from_two_leaves over the witness pool. *)
End Qz127c.

Module Qz127d.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz8f1.
Import Qz907 Qza1.
Import alignment.
Import Qz398 Qz125f Qz125e Qz1279 Qz127a Qz127b Qz127c Qz1053 Qzb48 Qz44f Qz434 Qz1a0 Qzb6a Qz126d Qz22 Qzb0 Qz8ae Qz3af Qz908 Qzb4 Qz386 Qz99 Qz9d Qz3d4 Qz909 Qz890 Qz7ce Qz2ef.
(* node_new_ext writes its whole header, including the null cache. *)
Theorem extension_header_fields {F} (s t:state 64 F) nib len child out:
code s=guest_table ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q /\memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 16)%w=panSem.Word(n2w 0) /\
memory t(q+n2w 32)%w=panSem.Word nib /\memory t(q+n2w 40)%w=panSem.Word len /\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & ptr & u & v & [= <-] & L & Init & Fields & ->).
unfold lookup_code in L;rewrite Code,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st) in Init end.
destruct(heap_alloc_return callee u (n2w 56) ptr Code ltac:(unfold has_word;change(FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity) Init) as (q & _ & _ & _ & -> & _).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u)) in Fields.
assert(T:store_trace entry q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext)).
{ apply extension_node_trace;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl T Fields) as (Val & _ & Mem).
exists q;split;[exact Val|];cbn [leave_local set_locals memory].
assert(Fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) (extension_node_writes nib len child)) by repeat constructor.
repeat split.
all: rewrite (Mem _),read_written_offset;[reflexivity|reflexivity|exact Fit].
Qed.
(* node_new_ext over the witness pool: a fresh extension to a live child. *)
Theorem witness_pool_new_ext {F}(start s t:state 64 F) h hp out sec live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_ext)s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 56))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
witness_pool_at t h(heap_next hp(n2w 56))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(extension_fresh s t hp ret C Ptr HLim Sc E) as Fresh.
destruct(extension_header_fields s t nib len child ret C Ni Nl Nc E)as(q & Rq & Tag & C16 & _ & _ & L48).
pose proof Fresh as(Ret & _ & _ & G & Outside).
rewrite Ret in Rq;injection Rq as <-.
rewrite(proj1 WORD_ADD_0 hp)in Tag.
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(witness_pool_fresh s t h hp out sec live kinds 56 ret extension_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |rewrite C16;cbn;lia| |intros off Key;discriminate Key].
- cbn[stored_edges];rewrite L48;cbn[theWord];destruct Ch as[Z|I];[now left|right;left;exact I].
- rewrite L48;cbn[theWord];intro Eq;subst child;destruct Ch as[Z|I];[exact(Nz Z)|pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia].
Qed.
(* A pool grown above hp, with r a live child of it. *)








(* The end of the leaf split: an extension over the new branch when the shared prefix is nonempty. *)


Lemma load_field_word {F}(s:state 64 F) key n off:
has_word s key n ->memaddrs s(n+n2w off)%w ->
eval s(panLang.Load One(Op asm.Add[Var Local key;panLang.Const(n2w off)]))=Some(ValWord(theWord(memory s(n+n2w off)%w))).
Proof.
intros K D;pose proof(increment_eval _ _ _ (n2w off)K)as E;unfold increment in E.
set(a:=Op asm.Add[Var Local key;panLang.Const(n2w off)])in *.
cbn [eval];rewrite E;cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _) as[Ok|Bad];[destruct(memory s(n+n2w off)%w);reflexivity|contradiction].
Qed.
(* The mismatch arm of _insert_into_leaf: a branch over the old leaf's suffix and the inserted suffix,
   under an extension for a nonempty shared prefix. *)
End Qz127d.

Module Qz127e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd1 Qzae Qzb2 Qzaf Qz9b Qzc54 Qzc67 Qzca Qzcc Qzb0 Qz96 Qz8e5 Qzd Qzb Qz1e Qz8e9 Qz8af Qz8f0 Qzc16 Qz3c6 Qz434 Qz22 Qz8a Qz197 Qz12c Qz1a0 Qz392 Qzf Qz2c0.
Import Parameters.
Import Qzd1 Qze5 Qzc64 Qzc53 Qzc65 Qzc52 Qzc51 Qz96 Qz1e Qzb Qz99.
Import Qzc68 Qzc69 Qz126c Qz125d.
Import Qz1272 Qz91e Qz891 Qz8aa Qz1270 Qz327 Qz398 Qzc6 Qz1273 Qz545 Qz856 Qz854.
Import Qzc6d Qzcf Qzcb Qz1275 Qz1276 Qz1274 Qz91d.
Import Qz1278 Qz923 Qz1053 Qz125e Qz127b Qz127d Qz1279 Qz127a Qz922 Qz8ae Qzb0 Qz730 Qz706 Qz1a0 Qz44f Qz434 Qz126d Qz1d0 Qz15 Qz8a Qz8b6 Qz1e3 Qzb6a Qz125f Qz1dd.
Open Scope N_scope.
Local Opaque evaluate.
(* Key slices carried by the witness setter: a nibble slice below the floor, disjoint from the live blocks and
   above the key workspace. *)
Inductive path_region :=
| AboveAddress (low:N)
| OutsideInterval (low left right:N)
| InheritedOrFresh (floor:N) (inherited:N->Prop).
Coercion AboveAddress : N >-> path_region.
Definition path_allowed region address:Prop:=match region with
| AboveAddress low=>low<=address
| OutsideInterval low left_edge right_edge=>low<=address /\(address<left_edge \/right_edge<=address)
| InheritedOrFresh floor inherited=>inherited address \/ floor<=address
end.
Definition path_fresh_floor region:=match region with
| AboveAddress low=>low
| OutsideInterval low _ right_edge=>N.max low right_edge
| InheritedOrFresh floor _=>floor
end.
Lemma path_allowed_fresh region x:path_fresh_floor region<=x ->path_allowed region x.
Proof. destruct region;cbn;intros;try lia;right;assumption. Qed.

Definition witness_key_slice {F}(s:state 64 F) floor lo(live:word 64->Prop) kinds(key len:word 64):=
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) /\
(forall a,nibble_cells key(w2n len)a ->path_allowed lo(w2n a)).
Definition witness_paths {F}(s:state 64 F) floor lo live kinds:=separated_graph_paths s floor live kinds /\
(forall n,live n ->path_block(kinds n) ->forall key len,
memory s(n+n2w 32)%w=panSem.Word key ->memory s(n+n2w 40)%w=panSem.Word len ->
forall a,nibble_cells key(w2n len)a ->path_allowed lo(w2n a)).
Lemma witness_paths_slice {F}(s:state 64 F) floor lo live kinds n:
witness_paths s floor lo live kinds ->live n ->path_block(kinds n) ->
exists key len,memory s(n+n2w 32)%w=panSem.Word key /\memory s(n+n2w 40)%w=panSem.Word len /\witness_key_slice s floor lo live kinds key len.
Proof.
intros(Sep & Up) In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj).
exists key,len;split;[exact P|split;[exact L|split;[exact Sl|split;[exact Dj|exact(Up n In Pb key len P L)]]]].
Qed.
(* Writes confined to live cells away from path headers, or above the floor. *)
Lemma witness_key_slice_writes {F}(s t:state 64 F) floor lo live kinds key len:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
witness_key_slice s floor lo live kinds key len ->witness_key_slice t floor lo live kinds key len.
Proof.
intros Cap D Be W(Sl & Dj & Up);split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact(conj Dj Up)].
Qed.
Lemma witness_paths_writes {F}(s t:state 64 F) floor lo live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
witness_paths s floor lo live kinds ->witness_paths t floor lo live kinds.
Proof.
intros Cap D Be W H(Sep & Up);split;[exact(paths_writes s t floor live kinds Cap D Be W H Sep)|].
intros n In Pb key len P L;destruct(H n In Pb)as(H32 & H40);rewrite H32 in P;rewrite H40 in L;exact(Up n In Pb key len P L).
Qed.
(* Growth above an aligned old heap pointer: old slices stay, at the new floor and against the grown pool. *)
Lemma witness_key_slice_grow {F}(s t:state 64 F)(hp next:word 64) lo live kinds more ks key len:
aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
witness_key_slice s(w2n hp)lo live kinds key len ->witness_key_slice t(w2n next)lo more ks key len.
Proof.
intros Al G D Be Old Fresh Same(Sl & Dj & Up).
destruct(slice_survives s t hp next key len live kinds more ks Al G D Be Old Fresh Same Sl Dj)as(Sl' & Dj').
exact(conj Sl'(conj Dj' Up)).
Qed.
Lemma witness_paths_grow {F}(s t:state 64 F)(hp next:word 64) lo live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->trie_blocks(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall n,more n ->~live n ->path_block(ks n) ->exists key len,memory t(n+n2w 32)%w=panSem.Word key /\memory t(n+n2w 40)%w=panSem.Word len /\
witness_key_slice t(w2n next)lo more ks key len) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n next)lo more ks.
Proof.
intros Al G Blocks D Be Old Fresh Same New Paths.
pose proof(w2n_lt hp)as HpL.
assert(Hd:forall n o,live n ->path_block(kinds n) ->o<=40 ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Pb O;pose proof(proj1 Blocks n In)as Fit.
assert(48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
apply Old;rewrite frame_slot_offset by lia;lia. }
split.
- intros n Mn Pb;destruct(classical_dec(live n))as[In|Out].
+ rewrite Same in Pb by exact In.
destruct(witness_paths_slice s(w2n hp)lo live kinds n Paths In Pb)as(key & len & P & L & Ks).
destruct(witness_key_slice_grow s t hp next lo live kinds more ks key len Al G D Be Old Fresh Same Ks)as(Sl & Dj & _).
exists key,len;rewrite(Hd n 32 In Pb ltac:(lia)),(Hd n 40 In Pb ltac:(lia));exact(conj P(conj L(conj Sl Dj))).
+ destruct(New n Mn Out Pb)as(key & len & P & L & Sl & Dj & _);exists key,len;exact(conj P(conj L(conj Sl Dj))).
- intros n Mn Pb key len P L;destruct(classical_dec(live n))as[In|Out].
+ rewrite Same in Pb by exact In.
rewrite(Hd n 32 In Pb ltac:(lia))in P;rewrite(Hd n 40 In Pb ltac:(lia))in L.
exact(proj2 Paths n In Pb key len P L).
+ destruct(New n Mn Out Pb)as(key' & len' & P' & L' & _ & _ & Up).
rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-;exact Up.
Qed.
(* Sub-slices: a suffix and a prefix of a carried slice are carried. *)
Lemma witness_key_slice_suffix {F}(s:state 64 F) floor lo live kinds key len off:
floor<dimword 64 ->witness_key_slice s floor lo live kinds key len ->off<=w2n len ->
witness_key_slice s floor lo live kinds(key+n2w off)%w(n2w(w2n len-off)).
Proof.
intros Cap(Sl & Dj & Up) Off.
assert(Sub:forall a,nibble_cells(key+n2w off)%w(w2n(n2w(w2n len-off):word 64))a ->nibble_cells key(w2n len)a).
{ intros a(i & I & ->);rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia).
exists(off+i);split;[lia|f_equal;rewrite <-word_add_n2w;word_ring]. }
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|S];[left;subst len;change(w2n(n2w 0:word 64))with 0 in Off|right;exact(nibble_slice_suffix s key len floor off Cap S Off)].
assert(off=0)by lia;subst off;reflexivity.
Qed.
Lemma witness_key_slice_prefix {F}(s:state 64 F) floor lo live kinds key len pl:
witness_key_slice s floor lo live kinds key len ->w2n pl<=w2n len ->witness_key_slice s floor lo live kinds key pl.
Proof.
intros(Sl & Dj & Up) Le.
assert(Sub:forall a,nibble_cells key(w2n pl)a ->nibble_cells key(w2n len)a)by(intros a(i & I & ->);exists i;split;[lia|reflexivity]).
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|(Fit & Pre)].
- left;subst len;change(w2n(n2w 0:word 64))with 0 in Le;rewrite <-(n2w_w2n pl);f_equal;lia.
- right;split;[lia|intros j J;apply Pre;lia].
Qed.
(* A fresh block at the old heap pointer: old paths grow; a fresh path block brings a carried slice. *)
Lemma witness_paths_fresh {F}(s t:state 64 F)(hp next:word 64) lo live kinds k:
aligned 3 hp ->w2n hp+trie_block_bytes k<=w2n next ->trie_blocks(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<w2n hp ->memory t a=memory s a) ->
(path_block k ->exists key len,memory t(hp+n2w 32)%w=panSem.Word key /\memory t(hp+n2w 40)%w=panSem.Word len /\
witness_key_slice s(w2n hp)lo live kinds key len) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n next)lo(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros Al Room Blocks D Be Below New Paths.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Below;lia).
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same:forall n,live n ->extended_kind kinds hp k n=kinds n).
{ intros n I;unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]. }
apply(witness_paths_grow s t hp next lo live kinds _ _ Al ltac:(pose proof(trie_minimum_block k);lia) Blocks D Be Old Fresh Same);[|exact Paths].
intros n[I| ->]Out Pb;[contradiction|].
unfold extended_kind in Pb;destruct(decide(hp=hp))as[_|No];[|contradiction].
destruct(New Pb)as(key & len & P & L & Ks);exists key,len;split;[exact P|split;[exact L|]].
exact(witness_key_slice_grow s t hp next lo live kinds _ _ key len Al ltac:(pose proof(trie_minimum_block k);lia) D Be Old Fresh Same Ks).
Qed.
Theorem witness_new_leaf_paths {F}(start s t:state 64 F) h hp out sec live kinds nib nlen vp vl ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_leaf)s ->
witness_pool_at s h hp out sec live kinds ->setter_value hp h kinds live vp vl ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib nlen ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn Paths Ks E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_leaf start s t h hp out sec live kinds nib nlen vp vl ret M B At Pool V Ni Nl Vp Vn E)as(_ & _ & Below & Pool').
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(published_leaf_key_fields s t hp nib nlen vp vl ret C Ptr HLim Ni Nl Vp Vn E)as(K32 & K40).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds leaf_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,nlen;exact(conj K32(conj K40 Ks)).
Qed.
Theorem witness_new_branch_paths {F}(start s t:state 64 F) h hp out sec live kinds ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_branch)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 176)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M B At Pool Paths E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_branch start s t h hp out sec live kinds ret M B At Pool E)as(_ & _ & Below & _ & Pool').
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds branch_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros[Pb|Pb];discriminate Pb.
Qed.
Theorem witness_new_ext_paths {F}(start s t:state 64 F) h hp out sec live kinds nib len child ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_node_new_ext)s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib len ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 56)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc Paths Ks E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_ext start s t h hp out sec live kinds nib len child ret M B At Pool Ch Ni Nl Nc E)as(Ret & _ & Below & Pool').
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(extension_header_fields s t nib len child ret C Ni Nl Nc E)as(q & Rq & _ & _ & K32 & K40 & _).
rewrite Ret in Rq;injection Rq as <-.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds extension_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,len;exact(conj K32(conj K40 Ks)).
Qed.
(* In-place writes of the setter rows touch only non-header words of a live node. *)
Lemma witness_paths_node_writes {F}(s t:state 64 F)(hp n:word 64) lo live kinds (os:list N):
trie_blocks(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=trie_block_bytes(kinds n) /\(path_block(kinds n) ->o<>32 /\o<>40)) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a<>memory s a ->exists o,List.In o os /\a=(n+n2w o)%w) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n hp)lo live kinds.
Proof.
intros Blocks In Os D Be W Paths;pose proof(w2n_lt hp)as HpL.
assert(Os1:forall o,List.In o os ->o+8<=trie_block_bytes(kinds n))by(intros o I;exact(proj1(Os o I))).
pose proof(node_field_keep hp n live kinds os(memory s)(memory t)Blocks In Os1 W)as Field.
apply(witness_paths_writes s t(w2n hp)lo live kinds HpL D Be);[|intros k Ik Pb|exact Paths].
- intros a Ch;left;destruct(W a Ch)as(o & I & ->);exists n;split;[exact In|].
pose proof(proj1 Blocks n In);pose proof(Os1 o I);rewrite frame_slot_offset by lia;lia.
- assert(R:48<=trie_block_bytes(kinds k))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Field;try exact Ik;try lia;(destruct(decide(k=n))as[->|Ne];[right;intro I;destruct(Os _ I)as(_ & AB);destruct(AB Pb);lia|now left]).
Qed.
End Qz127e.

Module Qz127f.
Import Base.
Import words.
Import panSem.
Import Qz1260 Qz1261 Qz125e Qz3c6 Qz91d Qz91e Qz127e Qz96 Qz8e9.
Open Scope N_scope.
Theorem frame_path_region {F}(s t:state 64 F)h hp next out root sec live kinds region writes:
trie_blocks(w2n hp)live kinds ->witness_paths s(w2n hp)region live kinds ->
writes_within writes(memory s)(memory t) ->disjoint_cells(cells(witness_memory h hp kinds live))writes ->
witness_path_graph_at t h next out root sec live kinds ->witness_paths t(w2n next)region live kinds.
Proof.
intros Blocks(_ & Region) Change Nodes End;split.
- destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sep & _);exact Sep.
- intros n In K key len P L;assert(Header:forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Change;intro Hit;refine(Nodes _ _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Bound;destruct K as[E|E];rewrite E in Bound|-*;cbn[trie_block_bytes]in Bound|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Header 32(or_introl eq_refl))in P;rewrite(Header 40(or_intror eq_refl))in L;exact(Region n In K key len P L).
Qed.
End Qz127f.
