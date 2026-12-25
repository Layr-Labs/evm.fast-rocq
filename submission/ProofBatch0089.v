From Candidate Require Import ProofBatch0014 ProofBatch0002 ProofBatch0038 ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0088 ProofBatch0084 ProofBatch0083 ProofBatch0065 ProofBatch0081 ProofBatch0035 ProofBatch0006 ProofBatch0057 ProofBatch0064 ProofBatch0054 ProofBatch0034 ProofBatch0044 ProofBatch0001 ProofBatch0021 ProofBatch0024 ProofBatch0003 ProofBatch0058 ProofBatch0012 ProofBatch0039 ProofBatch0010 ProofBatch0063 ProofBatch0056 ProofBatch0053 ProofBatch0051 ProofBatch0085 ProofBatch0041 ProofBatch0055 ProofBatch0078 ProofBatch0080 ProofBatch0011 ProofBatch0036 ProofBatch0075 ProofBatch0082 ProofBatch0076 ProofBatch0040 ProofBatch0037 ProofBatch0043 ProofBatch0028 ProofBatch0029 ProofBatch0052 ProofBatch0048 ProofBatch0045 ProofBatch0031 ProofBatch0023 ProofBatch0025 ProofBatch0049 ProofBatch0022 ProofBatch0042 ProofBatch0027 ProofBatch0050 ProofBatch0030 ProofBatch0032 ProofBatch0073 ProofBatch0062 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0005 ProofBatch0069 ProofBatch0070 ProofBatch0013 ProofBatch0009 ProofBatch0071 ProofBatch0059 ProofBatch0074 ProofBatch0077 ProofBatch0060 ProofBatch0033 ProofBatch0068 ProofBatch0015 ProofBatch0067 ProofBatch0061 ProofBatch0066 ProofBatch0046 ProofBatch0072 ProofBatch0087 ProofBatch0019 ProofBatch0020.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qz1f00.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Definition warm_charge_site(p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "warm_after_charge")|_=>false end.

Definition warm_local (ck:mlstring):prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local ck].

Lemma warm_charge_arenas {F}(s u:state 64 F) lower ck:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->
saved_pair_words Qz1e.entry_call s lower ->
reached Qz1e.entry_call s (warm_local ck) u ->lower<=clock u ->guest_arenas u.
Proof.
intros M Base U P Site Time.
refine(paired_source_arena warm_charge_site s u (warm_local ck) lower _ _ eq_refl eq_refl _ _ _ M Base U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Import Qz127b Qz12d0 Qz12c1 Qz12cf.
Lemma warm_post {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first addr c ret:
frame_record ev ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
(forall w,w2n heap_limit<=w2n w ->memory t w=memory s w) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Setup Ix Hi Fit Addr Cw Run.
set(P:=fun x:state 64 F=>message_setup_state x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
(forall w,w2n heap_limit<=w2n w ->memory x w=memory s w) /\(placed_frame_buffer s ev ->placed_frame_buffer x ev) /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,state_frame y=state_frame x ->P x ->P y).
{ intros x y Eq (A & High & Buf & B).
pose proof(f_equal (@memory_globals _)Eq)as G;pose proof(f_equal (@memaddrs 64 _)Eq)as D;pose proof(f_equal (@be 64 _)Eq)as E.
exact(conj(message_setup_same x y ev rec ev bs pl rows n bo arr tx log builder msg fence first G D E A)
(conj(fun w L=>eq_trans(f_equal (fun z=>memory z w) Eq)(High w L))(conj(fun b=>buffer_data_transfer x y ev G (Buf b))(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first B G D E)))). }
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(Move u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Move s en eq_refl(conj Setup (conj (fun _ _=>eq_refl)(conj (fun b=>b) Ix))))as(Live & _ & Buf & Ready & Order).
assert(S:supported_warm_entry en ev).
{ right;right;exists addr;split;[reflexivity|].
destruct Ready as((hp & _ & _ & _ & Hp & _) & _);exists hp;split;[exact Hp|right;auto]. }
apply(Move fin u Inner).
split;[exact(warm_account_setup en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(warm_account_high en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall)|].
split;[exact(fun b=>warm_account_buffer en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Live S WCall (Buf b))|].
split;[exact(proj1(warm_address_lookup_indexes en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Ready (or_introl(conj Hi Fit)) eq_refl S WCall))|].
exact(warm_address_handle_order en fin ev rec ev bs pl rows n bo arr tx log builder msg fence first addr rv Fr Fr M Live Order eq_refl S WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Setup (conj (fun _ _=>eq_refl)(conj (fun b=>b) Ix))).
Qed.

Import Qze99 Qz129a Qz1cfb Qzf19 Qzebc Qzd7b Qz1cfa Qzc08.
Lemma balance_warm_reads {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck:
guest_arenas s ->mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
locals t=locals s /\guest_arenas t /\(forall i,i<280 ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) /\exists aa ak,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
assert(Setup:message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(executing_scratch_ptr s ev rec(proj1(proj1 Ix)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(warm_after_charge_rj2 en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(read_indexes_state_frame s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact Loc|].
pose proof(rj_frame z t o root stack ev rec tail l bs tx msg fence first N Ft I1)as Jt.
pose proof(message_setup_same s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(warm_post en z ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl) Hi Fit eq_refl eq_refl Body)as(Sz & High & Buf & Hz).
split;[exact(proj1(message_setup_same z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Ft)(f_equal (@memaddrs 64 _)Ft)(f_equal (@be 64 _)Ft) Sz))|].
split.
{ intros i Small;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;lia. }
split;[intros b0;exact(buffer_data_transfer z t ev (f_equal (@memory_globals _)Ft)(Buf b0))|].
destruct Sz as(_ & _ & St & _ & aa & ak & Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(linked_frame_transfer z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft (conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal (@memory_globals _)Ft)(f_equal (@memaddrs 64 _)Ft)(f_equal (@be 64 _)Ft)).
Qed.
End Qz1f00.

Module Qz1f01.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qz1cc4 Qz12ba Qz1d05.
Import Qz127b.
Theorem buffered_code_read_post input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
guest_arenas z /\(placed_frame_buffer en ev ->placed_frame_buffer z ev) /\exists aa ak,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena (N & J & LF & Ix & Handles) Key Hi Fit Run.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
assert(Setup:message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Ix as(R & Cache & Ac & Bl).
pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first target D
(reached_trans _ _ _ _ _ _ Sys Site)U P (N.le_trans _ _ _ Time Ck) Sponge N J R Cache (conj Ac Bl) Order Key Hi Fit Run)as Jz.
pose proof(initialized_high_ext_read_indexes input ctxt s0 k sys en z lower target v bs pl rows n bo arr tx log builder msg fence first D
Sys Site U P Time Sponge R Bl Ac Cache Order Key Hi Fit Run)as Iz.
destruct(reached_initialized_ext_setup input ctxt s0 k sys en en z target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site (reached_root _ _) U P Time Sponge Ix Order Key (or_introl(conj Hi Fit)) Fr Fr (N.le_refl _) Setup Handles Run)
as((Az & _ & St & _ & aa & ak & Lz) & Hz & Buf).
split;[exact Az|split;[exact Buf|]].
exists aa,ak;exact(conj N(conj Jz(conj(conj St Lz)(conj Iz Hz)))).
Qed.

Theorem code_read_post input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
exists aa ak,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Hi Fit Run.
exact(proj2(proj2(buffered_code_read_post input ctxt s0 k sys en z target v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run))).
Qed.
End Qz1f01.

Module Qz1f02.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz4f5 Qz12fe.

Import Qz1eff Qz1f00 Qz1efd Qze05 Qz477 Qzc14 Qze68 Qze6a Qz450 Qz129a Qz186f Qz1c5b Qze99.

Lemma balance_post_frame {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
(exists a b,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x) ->
exists a b,bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Frame(a & b & B);exists a,b;exact(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame B).
Qed.

Lemma balance_phrase {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
evaluate(stmt,x)=(r,y) ->launch_flow r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Check M (N & J & LF & LH) Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
split;[exact N|split;[exact(checked_stack_keep x y o root stack ev rec tail l bs tx msg fence first stmt fuel r Check M N J Run Good)|split]].
- exact(linked_phrase_flow stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr LF Run Good).
- exact(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr(conj(proj1 LF)LH) Run Good)).
Qed.

Import Qz1f01.
Definition account_lookup_name (ext:bool):=if ext then strlit "ext_code_of" else strlit "get_account".
Definition account_lookup_body (ext:bool):=function_body(if ext then guestFn_ext_code_of else guestFn_get_account).
Definition account_lookup_shape (ext:bool):=if ext then Comb[One;One] else One.
Theorem account_tail_reads input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & _)|(u1 & l1 & _ & S1 & M1 & B1 & _ & _ & _ & R1 & F1)];[exists a,b;exact Done|apply(balance_post_frame h l1 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(balance_post_frame h l2 l1 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F2).
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & _)|(u3 & l3 & c & S3 & M3 & B3 & _ & _ & Loc3 & R3 & F3)];[exists a,b;exact Done|apply(balance_post_frame h l3 l2 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exists a,b;exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b chg 2 _ Cc M3 B3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(balance_post_frame h last l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(Post:exists a1 b1,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(account_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia) Body)as(Hz & Lz).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exists a1,b1;exact(balance_phrase h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct
(path_mapped _ _ _ _ Ms Next)(bal_inv_frame h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz) Tail Lf).
Qed.
End Qz1f02.

Module Qz1f03.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz12fe.

Import Qz1eff Qz1f00 Qz1efd Qze05 Qz477 Qzc14 Qze68 Qze6a Qz450 Qz129a Qz186f Qz1c5b Qze99.

Import Qz1f02 Qz4f5 Qz127b.
Definition copy_bindings (q:prog 64):prog 64:=
(panLang.DecCall (strlit "av") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "addr") One (strlit "to_address_masked") [(panLang.Var Local (strlit "av"))]
(panLang.DecCall (strlit "mstart") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "cstart") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "size") (Comb [One; One; One; One]) (strlit "stack_pop") []
(panLang.DecCall (strlit "n") One (strlit "sat_word") [(panLang.Var Local (strlit "size"))]
(panLang.DecCall (strlit "w") One (strlit "words_of") [(panLang.Var Local (strlit "n"))]
(panLang.DecCall (strlit "x") (Comb [One; One]) (strlit "extend_memory_cost1") [(panLang.Var Local (strlit "mstart")); (panLang.Var Local (strlit "size"))]
(panLang.DecCall (strlit "acc") One (strlit "access_gas_cost") [(panLang.Var Local (strlit "addr"))]
(panLang.DecCall (strlit "cost") One (strlit "add_sat") [(Op asm.Add [(panLang.Var Local (strlit "acc")); (panLang.Const (n2w 100)); (Panop panLang.Mul [(panLang.Const (n2w 3)); (panLang.Var Local (strlit "w"))])]); (RField 0 (panLang.Var Local (strlit "x")))] q)))))))))).

Import Qz1efe.
Lemma meter_cells_chain {F}(x y z:state 64 F)ev:
meter_cells x y ev ->meter_cells y z ev ->meter_cells x z ev.
Proof. intros A B i I;exact(eq_trans(B i I)(A i I)). Qed.

Import Qz1cfe.

Lemma copy_heap_chain {F}(s t u:state 64 F):
operand_heap s t ->operand_heap t u ->operand_heap s u.
Proof.
intros(G & D & B & W)(G' & D' & B' & W').
refine(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)_))).
intros a I;exact(eq_trans(W' a I)(W a I)).
Qed.

Theorem copy_binding_reads {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
mapped h ->placed_frame_buffer h ev ->bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells h t ev /\operand_heap h t) /\placed_frame_buffer t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(meter_cells h u ev /\operand_heap h u) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(meter_cells h t ev /\operand_heap h t) /\placed_frame_buffer t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\(meter_cells h u ev /\operand_heap h u) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame [(Fin & (K & H) & Bt)|(u & last & c & A & M & Buf & I & K & D & C & E & Eq)].
- left;split;[exact(bal_inv_frame h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(placed_frame_buffer(state_frame y)ev);rewrite Frame;exact Bt].
split;[|exact(operand_heap_frame h x y Frame H)].
intros i Off;unfold gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:operand_heap h h)by(repeat split;intros;reflexivity).
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & H) & Bt)|(u1 & l1 & v1 & S1 & M1 & B1 & (K1 & H1) & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj(conj(meter_cells_chain h h _ ev G0 K)(copy_heap_chain h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(meter_cells_chain h h u1 ev G0 K1)as G1.
pose proof(copy_heap_chain h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & H2) & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(meter_cells_chain h u1 u2 ev G1 K2)as G2.
pose proof(copy_heap_chain h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(bal_pop_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & H) & Bt)|(u3 & l3 & v3 & S3 & M3 & B3 & (K3 & H3) & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj(conj(meter_cells_chain h u2 _ ev G2 K)(copy_heap_chain h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(meter_cells_chain h u2 u3 ev G2 K3)as G3.
pose proof(copy_heap_chain h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(bal_pop_step_reads _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)
as[(Done & (K & H) & Bt)|(u4 & l4 & v4 & S4 & M4 & B4 & (K4 & H4) & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj(conj(meter_cells_chain h u3 _ ev G3 K)(copy_heap_chain h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(meter_cells_chain h u3 u4 ev G3 K4)as G4.
pose proof(copy_heap_chain h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(bal_pop_step_reads _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)
as[(Done & (K & H) & Bt)|(u5 & l5 & v5 & S5 & M5 & B5 & (K5 & H5) & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj(conj(meter_cells_chain h u4 _ ev G4 K)(copy_heap_chain h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(meter_cells_chain h u4 u5 ev G4 K5)as G5.
pose proof(copy_heap_chain h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "sat_word") _ _ r Ar6 Ms S5 B5 R5 Good)
as[(Done & (K & H) & Bt)|(u6 & l6 & v6 & S6 & M6 & B6 & (K6 & H6) & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj(conj(meter_cells_chain h u5 _ ev G5 K)(copy_heap_chain h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(meter_cells_chain h u5 u6 ev G5 K6)as G6.
pose proof(copy_heap_chain h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "words_of") _ _ r Ar7 Ms S6 B6 R6 Good)
as[(Done & (K & H) & Bt)|(u7 & l7 & v7 & S7 & M7 & B7 & (K7 & H7) & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj(conj(meter_cells_chain h u6 _ ev G6 K)(copy_heap_chain h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(meter_cells_chain h u6 u7 ev G6 K7)as G7.
pose proof(copy_heap_chain h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "extend_memory_cost1") _ _ r Ar8 Ms S7 B7 R7 Good)
as[(Done & (K & H) & Bt)|(u8 & l8 & v8 & S8 & M8 & B8 & (K8 & H8) & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj(conj(meter_cells_chain h u7 _ ev G7 K)(copy_heap_chain h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(meter_cells_chain h u7 u8 ev G7 K8)as G8.
pose proof(copy_heap_chain h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(bal_access_step_reads _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)
as[(Done & (K & H) & Bt)|(u9 & l9 & v9 & S9 & M9 & B9 & (K9 & H9) & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj(conj(meter_cells_chain h u8 _ ev G8 K)(copy_heap_chain h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(meter_cells_chain h u8 u9 ev G8 K9)as G9.
pose proof(copy_heap_chain h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(bal_reader_step_reads _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "add_sat") _ _ r Ar10 Ms S9 B9 R9 Good)
as[(Done & (K & H) & Bt)|(u10 & l10 & v10 & S10 & M10 & B10 & (K10 & H10) & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj(conj(meter_cells_chain h u9 _ ev G9 K)(copy_heap_chain h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(meter_cells_chain h u9 u10 ev G9 K10)as G10.
pose proof(copy_heap_chain h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qz1f03.

Module Qz1f04.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz4f5 Qz12fe.

Import Qz1eff Qz1f00 Qz1efd Qze05 Qz477 Qzc14 Qze68 Qze6a Qz450 Qz129a Qz186f Qz1c5b Qze99.

Import Qz1f02 Qz1f03 Qze89 Qz12d2 Qz127b Qz31e.
Definition copy_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition copy_warm:=warm_local(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq copy_charge(panLang.Seq copy_warm q)).
Lemma copy_warm_stops {F}(s t:state 64 F)o:mapped s ->evaluate(copy_warm,s)=(Some o,t) ->finish_or_error(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free evm_quiet_fn copy_warm=true)by(vm_compute;reflexivity).
exact(evm_free_sound(copy_warm,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

Definition writer_seen {F} main(h:state 64 F)ev f:Prop:=
exists q s args p ls rt rv z,reached main h q s /\calls_here q f args /\
Qz81.entry_call s f args p ls rt /\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->gas_cell z ev i=gas_cell s ev i.

Import Qz1bf7 Qz1bf8 Qzfb0.

Theorem copy_charge_reads input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_frame_buffer t ev /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & _) & Bt)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & _) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K). }
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ change(placed_frame_buffer(state_frame t)ev);rewrite F3.
exact(proj2(buffered_phrase copy_charge u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.

Definition copy_after_code:prog 64:=
(panLang.Seq
(panLang.If (Cmp NotEqual (panLang.Var Local (strlit "n")) (panLang.Const (n2w 0)))
(panLang.DecCall (strlit "ms") One (strlit "sat_word") [(panLang.Var Local (strlit "mstart"))]
(panLang.DecCall (strlit "cs") One (strlit "sat_word") [(panLang.Var Local (strlit "cstart"))]
(panLang.Call (Some (None, ( None))) (strlit "buffer_read") [(RField 0 (panLang.Var Local (strlit "code"))); (RField 1 (panLang.Var Local (strlit "code"))); (panLang.Var Local (strlit "cs")); (panLang.Var Local (strlit "n")); (Op asm.Add [(panLang.Load One (Op asm.Add [(panLang.Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (panLang.Var Local (strlit "ms"))])])))
panLang.Skip)
(panLang.Seq
(panLang.Call (Some (None, ( None))) (strlit "pc_add") [(panLang.Const (n2w 1))])
(panLang.Return (panLang.Const (n2w 0))))).
Definition copy_after_warm:prog 64:=
panLang.Seq (panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1 (panLang.Var Local(strlit "x"))])
(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]copy_after_code).
Lemma copy_prefix_shape:function_body guestFn_op_extcodecopy=copy_prefix copy_after_warm.
Proof. reflexivity. Qed.
End Qz1f04.

Module Qz1f05.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz4f5 Qz12fe.

Import Qz1eff Qz1f00 Qz1efd Qze05 Qz477 Qzc14 Qze68 Qze6a Qz450 Qz129a Qz186f Qz1c5b Qze99.

Import Qz127b Qz1b1e Qz1abc Qzf98 Qz1899 Qz1893 Qzdde Qz1303 Qz31e Qz479.
Lemma copy_expand_reads {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\
placed_frame_buffer t ev /\guest_arenas t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(extend_reserved_invocation start x site root stack ev rec tail l bs tx msg fence first Cs Root M N
site args(conj eq_refl eq_refl)x expand_body ls rt _ t (reached_root _ _)
(conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt & Rt) & Bt & At).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(executing_stack_floor x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(lookup_handles_heap_words x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(linked_driver_heap_words x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold gas_cell;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1f05.

Module Qz1f06.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Base.
Import words alignment.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzd5d Qze99 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import SourceSemantics Parameters.
Import Qz8d7 Qz2f2 Qz17c Qz450 Qz44f Qz23 Qz197 Qz31b Qz12ac Qz455 Qz18 Qz8e9 Qz5d5 Qze1 Qz31e Qz81 Qzc54 Qz129b Qze97 Qz5 Qz12ab Qz1e Qz159 Qzd6f Qzdda Qzcee Qz4f Qzd14.
Import Qz670.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz12a0 Qz18 Qz2ac Qz64 Qzf19 Qz54 Qz55 Qz81 Qzbfc Qz906 Qze3 Qze99 Qze97 Qz5 Qz12ab Qzab5 Qz1e Qz159 Qzddd Qz4f Qz173.
Import asm.
Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qz17c ProtectedGlobal.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96 Qzc0c.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz6aa Qzd4 Qz4a Qz184 Qz67 Qzc08 Qz159 Qz8c5 Qzebc.
Import Qzf84.
Import Qz1c6 Qz3 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54 Qz5 Qz6a5 Qz4f.
Import Qz8d5.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.
Import Qz1298.
Import Qzefe Qz128d Qz1291.
Import Qze19 Qzd65.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qz1293 Qz128c Qz128b Qzeb2.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz8b0 Qz8b5 Qz1da.
Import Qz8b6 Qzd66.


Import Qze67 Qzdf7 Qz120 Qzdb.
Import Qze65.
Import Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.

Import Qz1598 Qz1599.
Import Qz1888.
Import Qz3ca.

Import Qze6c.
Import Qze6b Qz4eb Qz4e9.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc.

Import Qzf64.
Import Qzfb1 Qz1886.
Import Qz1887 Qze66 Qzf23 Qze6d Qz4c0 Qzf24.




Import Qzddd.




Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.



Import Qz74d Qz74e Qz757.
Import Qz159b Qz159d.
Import Qz1784.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1b26 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz49.
Import Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz1cb.

Import Qz1b49 Qz48b Qz3c6 Qz1b47 Qz1ca Qz1984.


Import Qzfcc Qz1a8 Qz1197 Qz1abc Qz17d Qzf98.
Import Qz1b4b.
Import Qz1b4e.

Import Qz1305 Qz1303.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4.
Import Qz1897 Qz1894 Qz4b7.

Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz8b4 Qz4e8.
Import Qz159a.
Import Qz1883 Qz1885.
Import Qz1890.
Import Qz1898 Qz189a Qzf.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qz3c9.


Import Qz1b65 Qz1377 Qz670.
Import Qzf46 Qz5d5.

Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz86c Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe.
Import Qz1aea Qz1ae9.

Import Qz1afa.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz136f Qz136c Qz1369 Qz1279 Qz1372 Qz159 Qz1980 Qz1375 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qz18a4 Qze86 Qz195a.
Import Qze63.
Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz704 Qze72.

Import Qzd78 Qzf5e Qze75 Qzf3.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1376 Qz1959 Qz1b68 Qz188e.

Import Qz1867 Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz3ab Qz4f.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz1cc Qz189f.

Import Qz1b67.
Import Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c Qz54.

Import Qz473.
Import Qz17c Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz2c Qz1a9.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz2e2.
Import Qz2c8 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c7.
Import Qzeb.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd.
Import Qz3e1.



Import Qz3e2 Qz327 Qz60a Qz469.
Import Qz717.
Import Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1373.

Import Qz136e.
Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz3c8 Qz3db Qz8b3.
Import Qz15b0.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz157 Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz14b.

Import Qz50f Qz5b1 Qz5b0.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz6ba.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Qz50e Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz515.
Import Qzeb7 Qzeb8 Qzeb3.
Import Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qz5ae Qzed4.
Import Qzcd5 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qz4b7 Qz4bc Qz4b9 Qz9d.
Import Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz620 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz188b Qz189e Qz1893 Qzf31.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qz1312 Qz476.
Import Qz1af8 Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1659 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.

Import Qz60e.
Import Qz610 Qz611.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.

Import Qze5c Qz1870 Qz3e4 Qz321 Qz326.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qze34.
Import Qz8b4 Qze63 Qz3df Qz49f.
Import Qz18ac Qz60d Qz60c.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz36d Qz6b4 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0.
Import Qz188c Qz189f Qz188a Qz60b.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qzdf5 Qze19 Qz8b8 Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz877.
Import Qz88f Qz173 Qz7 Qz4ff.
Import Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8.
Import Qz2db Qz2ac Qz453 Qz8d4 Qz6a6 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz8eb.
Import Qz8ea Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc88 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662.
Import Qzd5f Qzd64 Qzd6f Qzdda Qz455 Qz319 Qz2f2.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz1c Qz712 Qz1ca Qz1d2.
Import Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz2b5 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzdbc Qzf55 Qze96 Qzf62.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872.

Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12e2 Qz12e7.


Import Qz12e9.

Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8.
Import Qzf6e Qzf75 Qz4f5.
Import Qzf89.

Import Qzf90 Qzf8b.
Import Qze67 Qzf92 Qz150.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.
Import Qz1da Qz1b0 Qz1b3.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qze1 Qze3.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5d Qz1c5f.
Import Qz1 Qz4d Qz67 Qzdd Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qz54 Qzed2 Qz6a4 Qz159 Qzd60 Qz8c5 Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc.
Import Qzf27.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1304.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.

Import Qz1bec Qz1bed Qz1c19 Qz1c1b Qz1c1d Qz1c1e Qz1b26.
Import Qz1cf8 Qz1bf1 Qz1c1f.
Import Qzf46 Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qz895 Qzf3b Qzf39.
Import Qz133d Qz1310 Qz130e Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899.
Import Qzeff Qzf79 Qz1c4d.
Import Qzebd Qzec2 Qzf76 Qzeed Qz6a5 Qz158 Qzc08 Qzd62 Qz4e8 Qz8b1.
Import Qz906 Qz184 Qz8c.
Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88 Qz127b Qz12c1.
Import Qz1296 Qz1299.
Import Qz8f2 Qz12de Qz12e4.
Import Qzdf2.

Import Qzf84 Qz12e5.
Import Qz1cf9 Qz1c5c.
Import Qzf6c Qzf72 Qzf26 Qz1305 Qz701 Qz185 Qz1cfb Qzef6 Qzf0c Qz679 Qzc14 Qze89 Qz491 Qz48f Qze05 Qz4c6 Qz1a8 Qz1b27 Qz1300 Qze93.
Import Qzf19 Qz1288.

Import Qz127d.
Import Qz127c Qz1289.
Import Qzd5d Qzdf6 Qzd65.
Import Qz129b Qz127e Qz12b0.

Import Qz12b4 Qz12b3.
Import Qz12b2 Qz12b9 Qz12c0 Qz1c50 Qz1c5b Qz186f.
Import Qz8c3 Qze1c.
Import Qzddd Qz12b1.
Import Qz8f3 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Import Qzcca.
Import Qz1cfc Qz1d04 Qz1d00 Qz1d01.
Import Qz1cfa Qz127f Qz18d Qz12e6.
Import Qz6a8 Qz1b0f Qzf0d.
Import Qz1aaf Qz670.
Import Qz1b10.
Import Qz17d Qz1017 Qz165e Qz8f Qz473 Qz477 Qz55.
Import Qz1b13 Qz1b17 Qz1b18.
Import Qz1ad9 Qz1b19 Qz1acd Qz1018.
Import Qz1b0a Qz1ac2 Qz1ac1 Qz1acb Qz1b01 Qz1ac5 Qz1ac6 Qz1ace Qzf99 Qzf9a Qz1ae2 Qz18e Qz49.
Import Qz1abc Qz1b1d Qz1b16.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.

Import Qz1d05 Qz1b51 Qz1b25 Qz1b1c Qz1b1e Qz1303.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* A write confined to [scratchStart, rec) keeps rj_inv. *)
Theorem rj_window_write {F}(s t o:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx & Cx & Ox)Gl D B Low High.
pose proof Cx as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Lim & BsF & TxF & Fe0 & Mg & Fi & Bs & Ts & Bl & Tx & Wa & Gr & Un & Bd).
change(w2n heap_limit)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1 & Cw2);apply Low;destruct(Bd b len Ob)as(_ & _ & E);lia. }
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n rec<=w2n r0 /\pair_packet s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj(N.le_refl _)(full_pair s ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell s p 136=panSem.Word tab ->
w2n rec<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp s ev rec tail Px)as(hp0 & Hp0).
assert(E0:hp0=hp)by(unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(xinv_high_update s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold heap_ptr_at in *;now rewrite Gl|lia].
+ intros a A;destruct(active_cell_shape_hp s ev rec hp a(full_pair s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* apply Low;lia.
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & _);exact(Track b len a Ob Cw).
- split.
+ apply(chain_keep s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & _);destruct(Hdr p r0 I tab Tb)as(Ht & Hp2).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qz1f06.

Module Qz1f07.
Import asm.
Import Qz1c6.
Import Qz4f.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz81 Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz55 Qz18.
Import Qze3 Qz1e.
Import SourceSemantics.
Import Qz1efd Qz1cf8 Qz1c5b Qz1cf9 Qz1374 Qz1b51 Qz1c1f Qz473 Qzde Qzf26 Qz1305 Qzf21 Qz12fe Qz12bc Qzdf7 Qz44f Qz8b8 Qz23 Qz2ac Qzd4 Qz8b1 Qz1300.
Local Opaque evaluate guestAst guest_table.

Import Qz1cfc Qz459 Qz454 Qz318 Qz5f7 Qz63 Qzf88 Qz1c61 Qz12e6 Qzf6f Qz18d Qz679 Qz54 Qz159.
Import extra.
Import Qzf6c Qz701 Qz18e Qze6b Qz1984 Qz1b27 Qz185 Qz1af7 Qz173 Qz4c6 Qz4b5 Qz4f5 Qz12fe.

Import Qz1eff Qz1f00 Qz1efd Qze05 Qz477 Qzc14 Qze68 Qze6a Qz450 Qz129a Qz186f Qz1c5b Qze99.

Import Qz1f02 Qz1f03 Qze89 Qz12d2 Qz127b.
Import Qz1f04 Qz1f05 Qz1f01 Qzf98 Qz12c1.
Import Qz6f5 Qz1b25 Qz1b20 Qz1f06 Qz31e Qz479 Qz1303 Qzdde Qz165e.
Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).

Import Qz1efe Qz1bf7 Qz1bf8.
Lemma copy_buffer_reads {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\meter_cells x z ev.
Proof.
intros Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_ & TopBound & _);change(w2n ev+280<=2965299200)in TopBound.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Definition copy_guard:=match copy_after_code with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match copy_after_code with panLang.Seq _ p=>p|_=>panLang.Skip end.

Lemma copy_tail_reads {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\(metered_stack h x ev rec ->metered_stack h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\(metered_stack h x ev rec ->metered_stack h u ev rec)).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(fun A=>metered_data h s t ev rec E (G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_reads u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy(fun A=>metered_fields h u y ev rec (K A) (proj1(proj1(proj1(proj2 By)))) Cells))). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I & Bz & K);exact(conj I(conj Bz K)).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I & By & K).
split.
+ exact(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r
ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+ split.
{ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
exact(proj2(buffered_phrase copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S) Fr (conj(proj1(proj1(proj2(proj2 I))))By) R Lf)). }
intro A;destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
exact(metered_chain h y z ev rec (K A)(metered_phrase copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S) Fr Gap (proj1(K A)) R Lf)).
Qed.
End Qz1f07.

Module Qz1f08.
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
Import Qz2c8 Qz31e Qz5 Qz3 Qz81 Qze1 Qz318 Qz1adb Qz61c Qz1010 Qz8b1.
Import Qz1adc Qz1f07 Qz1f04 Qze3.
Import Qz1383 Qz1bd1 Qz1067 Qz1c11 Qz1218 Qz11ff Qz1c09 Qz1eec Qz1c12 Qz11c8 Qz6ac Qz8f2 Qzdf7 Qz18 Qzc0d.

Definition world_mark:=is_call_to(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees read_storage_body).
Definition read_member:=member_name read_helpers.
Definition other_sload_helpers:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(function_body guestFn_op_sload))).
Definition other_member:=member_name other_sload_helpers.
Example storage_scope_checks:
forallb(excluded_entry world_mark read_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)read_member)(functions guestAst)=true /\
excludes_site(fun _=>false)read_member read_storage_body=true /\
forallb(excluded_entry world_mark other_member)(functions guestAst)=true /\
forallb(fun f=>bool_decide(f=strlit "get_storage")||other_member f)(callees(function_body guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem sload_world_origin {F}(h y:state 64 F):
code h=guest_table ->reached(function_body guestFn_op_sload)h after_storage_mark y ->
exists site x args ls rt,lreach(function_body guestFn_op_sload)h site x /\
calls_here site(strlit "get_storage")args /\
Qz81.entry_call x(strlit "get_storage")args read_storage_body ls rt /\
lreach read_storage_body(set_locals ls(dec_clock x))after_storage_mark y.
Proof.
intros C At.
destruct storage_scope_checks as(M & G & B & Outside & All).
destruct(first_called_scope _ _ _ _ At)as[L|(site & x & f & args & b & ls & rt & L & Here & En & Rest)].
{ exfalso;refine(ncall_reach _ _ _ _ (strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")] _ L (conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(calls_callees _ _ _ _ (Qz1218.lreach_sub _ _ _ _ L) Here)as In.
pose proof(proj1(forallb_forall _ _) All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(reached_mark_is_lexical _ _ _ (set_locals ls(dec_clock x)) _ _ M G B Cx Rest eq_refl).
- pose proof(excluded_body _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(excluded_reach _ _ Outside _ (set_locals ls(dec_clock x)) _ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.

Import Qz1eea Qz5d5 Qz2ac Qz1e.
Import SourceSemantics Parameters.

Definition sload_get_entry {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
forall site x args ls rt,
lreach(function_body guestFn_op_sload)h site x ->
calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args read_storage_body ls rt ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) /\
exists ws item,witness_cache_after_workspaces start ws /\cache_key_apart ws item bs /\
cached_layout ws item (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.

Theorem sload_world_from_get {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped h ->storage_key_order bs tx ->
sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first ->
sload_before_world start h.
Proof.
intros M Order Get y At.
destruct(sload_world_origin h y (proj1 M) At)as(site & x & args & ls & rt & L & Call & En & Inside).
destruct(Get site x args ls rt L Call En)as(Sk & ws & item & Work & Key & Layout).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] Mx Key Layout Sk Order Inside (conj eq_refl eq_refl))
as(hp & Heap & _ & Limit & _ & Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.

Theorem cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
storage_key_order bs tx ->sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first ->
cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(sload_cache_from_mark input ctxt s0 k sys h lower D M Sys At Time U P
(sload_world_from_get start h bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)) Order Get)).
Qed.
End Qz1f08.

Module Qz1f09.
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
Import Qz8c3 Qz1c4e Qz1c6 Qz8d7 Qz8b7 Qz3 Qz1 Qz44f Qz23 Qz1297 Qz1281 Qze2e Qz18 Qz186f Qz12bf Qz185f Qz185e Qze1c Qz1c51 Qz1c4f Qz1c4d Qz1c53 Qz2ac Qz5d5 Qzcdb Qz81 Qz11c8 Qzf19 Qz54 Qze3 Qze99 Qze97 Qzf0d Qz12ad Qz1e Qz6a5 Qz159 Qzddd Qz1c58.
Open Scope N_scope.



(* Cache records can precede bs. Use the end of the workspace instead of
   the block record as the lower bound in the owned-cell argument. *)
Section AccountWatch.
Variable base : word 64.
Theorem cache_tri_block_lookup_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(owning_state_frame s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(owning_state_frame s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked /\RO marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(owning_high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(owning_heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(owning_block_read_mark_owned mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz & TzO).
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(owning_state_frame marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd & WdO & WdF).
exact(conj(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(owning_state_frame done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=after_account_mark(function_body guestFn_get_account_optional).
Theorem cache_tri_optional_account_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_t s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(owning_account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(frozen_owned owns base s0 s u(owning_transaction_read_mark_owned s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(owning_state_frame u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(owning_state_frame u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
destruct(owning_account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(RmarkO & _).
pose proof(frozen_owned owns base s0 mark marked(owning_transaction_read_mark_owned mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
destruct(cache_tri_block_lookup_tables root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)as(Lm & Lo & Lf).
exact(conj(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(owning_state_frame last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.

Lemma cache_tracked_below {F}(u:state 64 F) bs tx msg fence first owns hp a:
runtime_tables_owning u bs tx msg fence first owns ->heap_ptr_at u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Hp(_ & b & len & O & C1 & C2).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_ & _ & E);lia.
Qed.

(* The witness read in a get_account run keeps the tracked cells too. *)
Lemma cache_witness_tri input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
witness_cache_after_workspaces start base ->owns base 40 ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz) Read.
destruct(witness_dual input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

(* get_account keeps the message tables, the arbitrary-owns tables and every tracked cell. *)


End AccountWatch.
End Qz1f09.

Module Qz1f0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd65 Qz1c12 Qz1c09 Qz1c13 Qzd4 Qz3 Qz17c Qz1 Qz318 Qz18 Qzdf2 Qz1c4d Qzf0d Qz5 Qz670 Qzc08 Qz889 Qz6a5 Qzf83 Qz159 Qzc06 Qzebc Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import alignment.



Definition cache_ownership ws item bs pl rows n bo arr tx log builder fence first b len :=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ cache_regions ws item b len.

Lemma cache_owns {F}(s:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h & Ptr & _ & _ & Low & C) & _ & _ & hp & old & fresh & warm &
(H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Sep).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Old|New] Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len [Old|New];[exact(Bounds b len Old)|exact(cache_regions_fit s hp ws item Low C b len New)].
Qed.

Lemma cache_owned_return {F}(s:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH &
Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+ intros q I;destruct(Items q I)as(R & Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _ (or_introl Old) Seg).
+ intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I) _ _ _ _ (or_intror New) Seg).
Qed.

Local Example setter_ws:keeps_key(strlit "ws")outside_state_init (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem cache_supported_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop & target & Ptr & (Grow & Cap) & _ & _ & _ & Post & Keep).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 M) setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Qz1f0a.

Module Qz1f0b.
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
Import Qz1c5b Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz8b7 Qz3 Qz17c Qz1 Qz44f Qz1c5a Qz23 Qz18 Qz185f Qz185e Qz1c51 Qz1c4f Qz1c4d Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qzf19 Qze3 Qze99 Qze97 Qzf0d Qz5 Qz1e Qz159 Qzddd Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Lemma tracked_account (base:word 64) input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
reached Qz1e.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(returning_account_frame_k input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(owning_state_frame u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(cache_tracked_below base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C) Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(cache_tri_optional_account_tables base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem get_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(cache_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz1f0b.

Module Qz1f0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qze71 Qze6b Qz1c09 Qz1c13 Qz8b7 Qze68 Qz2b5 Qzde Qz477 Qz1321 Qz18 Qz2c Qze6a Qz2ac Qze93 Qz81 Qz55 Qz5 Qz670 Qzc08 Qzdde Qz1577 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stack_ws_kept {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Kx).
Qed.

Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma cache_prefix_data (s t:state 64 F):
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep ((h & H & A & Cap & Low & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
assert(Ptr:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(intros p P;unfold heap_ptr_at;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame s t h h ws item R (N.le_refl _) Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(cache_regions_fit s h ws item Low R c len Seg)as(_ & _ & End).
change(w2n heap_limit)with scratchStart in Cap;unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Max & _).
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout (Ptr hp P) Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply Keep.
exact(N.le_trans _ _ _ (lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.

Lemma cache_stack_phrase stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_prefix_data s t _ (stack_ws_kept stmt s t fuel r Check M Run Flow) D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End Qz1f0c.

Module Qz1f0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1efd Qz1f0b Qz1f0c Qz1c13 Qzd4 Qz3 Qz1c1f Qz44f Qz23 Qz1305 Qz12bc Qz473 Qz1b51 Qzf21 Qzf26 Qz1300 Qz18 Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz1cf9 Qz1cf8 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.


Lemma cache_frame_eq {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal (@globals 64 _) Eq:globals y=globals x);reflexivity.
- rewrite(f_equal (@globals 64 _) Eq:globals y=globals x);reflexivity.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- intros a _;rewrite(f_equal (@memory 64 _) Eq:memory y=memory x);reflexivity.
Qed.

Theorem selfbalance_cache input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\ rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cc & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Cc & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Cc & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qz1f0d.

Module Qz1f0e.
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
Import Qz1c32 Qz8b7 Qz3 Qz17c Qz1 Qz2ee Qze92 Qz3c8 Qz184e Qz1a9 Qzde Qzd52 Qz473 Qz1ba Qz18 Qz1374 Qz2c Qz10 Qze93 Qz81 Qz54 Qz55 Qz1576 Qz165f Qz5 Qzc08 Qz1c5c Qzdde Qzc Qz159.
Import Qz107e.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Definition dispatch_return_frame {F}(x y:state 64 F):Prop:=
state_frame y=state_frame x \/
(mapped x /\memaddrs y=memaddrs x /\be y=be x /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
FLOOKUP(globals y)(builder_index_name true)=FLOOKUP(globals x)(builder_index_name true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P := (fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma rows_dispatch_words (s t:state 64 F) stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(rows_heap_step s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem rows_dispatch_call (Q:state 64 F->Prop)
(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)
(s t:state 64 F)(op:word 64) ev rec:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->P z /\Q z /\startup_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->P t /\Q t /\startup_stack t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & Qz & St).
split;[|exact(conj (Keep z (set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl) Qz)(startup_stack_data z (set_locals(locals s)z) ev rec eq_refl St))].
exact(rows_frame_step z (set_locals(locals s)z) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Qz & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+ right;destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(conj Mz(conj (eq_trans (f_equal (@memaddrs 64 _) End) D)(conj (eq_trans (f_equal (@be 64 _) End) B) _))).
rewrite(f_equal (@globals 64 _) End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);vm_compute;reflexivity.
+ intros a LowA;rewrite (f_equal (@memory 64 _) End:memory t=memory u);apply Words;lia.
- exact(startup_stack_data u t ev rec (f_equal (@memory_globals _) End)
(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(rows_frame_step u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(rows_dispatch_words entry u exception_fn _ (rows_frame_step z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End RowsDispatch.

Lemma placed_rows_dispatch {F} (Q:state 64 F->Prop)
(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y) main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
P y /\Q y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out /\Q out /\startup_stack out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(rows_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->P x /\Q x /\startup_stack x ev rec ->P y /\Q y /\startup_stack y ev rec).
{ intros x y SF (I & Qx & St);split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y (or_introl SF) _ Qx);intros;rewrite (f_equal (@memory 64 _) SF:memory y=memory x);reflexivity|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.

Lemma simple_rows_dispatch {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
P y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
intros P Body Call.
refine(proj1(placed_rows_dispatch (fun _=>True) (fun _ _ _ _ I=>I) main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R & St);exact(conj R(conj Logic.I St)).
Qed.
End Qz1f0e.

Module Qz1f0f.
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
Import asm.
Import Qz8c3 Qz182c Qz1572 Qz1574 Qz182d Qz184b Qz1860 Qzd4 Qz1 Qz127e Qz18 Qz54 Qz5 Qzc08 Qz6a5 Qz159 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_code_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->linked_code_cache s tx key ->has_word s(strlit "k")key ->
evaluate(mark_read_call 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before (h & item & P & Slot & Tr & Width & Bound) K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
set(tab:=table_address item)in *.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(read_query_phase true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(returning_mark_read s t 40 "k" tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 40=Word tab)by(change(gas_cell(state_frame en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & Ptr & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_intror(ex_intro _ (Build_record_table 40 52 56 8)(conj (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj (or_intror(or_intror(or_introl eq_refl))) SlotE)))) TargetE T Key V Body).
Qed.
End Qz1f0f.

Module Qz1f10.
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
Import Qz8c3 Qzd65 Qz185b Qz184f Qz8b7 Qzd4 Qz3 Qz1 Qz1386 Qz4a Qz18 Qz185e Qzf19 Qz54 Qze97 Qz5 Qz670 Qz6a5 Qz159 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(message_table_regions bs pl rows n bo arr tx log builder fence first).

Definition query_effect (s t:state 64 F):Prop:=
RM t /\memaddrs t=memaddrs s /\be t=be s /\
(forall off,List.In off [16;32;48;64] ->gas_cell t tx off=gas_cell s tx off) /\
forall hp,heap_ptr_at s hp ->mutable_cells s t tx hp.

Lemma query_trans (s u t:state 64 F):query_effect s u ->query_effect u t ->query_effect s t.
Proof.
intros(R & D & B & Slots & P)(T & Dt & Bt & St & Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj (fun i I=>eq_trans(St i I)(Slots i I)) _)))).
pose proof R as(h & _ & _ & _ & H & _).
intros hp Ptr;exact(mutable_append s u t bs pl rows n bo arr tx log builder msg fence first hp h (P hp Ptr)D B Slots R H (Q h H)).
Qed.

Lemma query_frame (s t:state 64 F):RM s ->state_frame t=state_frame s ->query_effect s t.
Proof.
intros R E.
refine(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)
(conj(f_equal (@memaddrs 64 F)E)(conj(f_equal (@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>gas_cell x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma query_from_words (s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall hp,heap_ptr_at s hp ->mutable_cells s t tx hp) ->query_effect s t.
Proof.
intros(h & _ & _ & _ & _ & _ & _ & _ & F0 & F1 & F2 & F3 & _) R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold gas_cell;apply Keep;unfold contained_word.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
Qed.

Lemma query_heap_words (s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->query_effect s t.
Proof.
intros R T H D B Keep.
apply(query_from_words s t R T D B).
- destruct R as(q & _ & _ & _ & P & _ & _ & A & C & E & G & J & _).
pose proof(heap_fold s hp q H P)as Eq;subst q.
intros a L;unfold contained_word in L;apply Keep;lia.
- intros q P;pose proof(heap_fold s hp q H P)as Eq;subst q.
exact(mutable_heap_words s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.

Lemma query_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
query_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[apply(query_from_words s t R T D B)|exact K].
- intro addr;exact(owning_transaction_read_mark_owned s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run tx 72 addr (or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(tx_mark_mutable s t bs tx msg fence first owns hp (Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run (or_introl eq_refl)).
Qed.

Lemma query_block_mark (s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
query_effect s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(query_from_words s t R T D B).
- intro addr;exact(owning_block_read_mark_owned s t bs tx msg fence first owns ret R M Run tx 72 addr
(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(block_mark_mutable s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End Qz1f10.

Module Qz1f11.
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
Import Qz8c3 Qz1c6 Qz182c Qz1f10 Qz184b Qz1860 Qz8d7 Qz8b7 Qz3 Qz1 Qz18 Qz185f Qz185e Qze1c Qz1c4f Qz2ac Qzcdb Qz81 Qz54 Qze97 Qzf0d Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first.
Lemma mark_message (s:state 64 F):G s ->RM s.
Proof.
intros A;exact(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 A))).
Qed.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.

Lemma catalog_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->G s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(beacon_block_mark head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value
Mm Start (account_block_key_frame_k s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit (Witness before done_ ret AtWitness (Move marked before Next W) Read)).
Qed.

Lemma catalog_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->G s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(mark_message s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
pose proof(beacon_account_mark true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(mark_message mark B)as Rm.
pose proof(beacon_account_mark false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) AddrM MarkM)as C.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(catalog_block marked last key value AtBlock C BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End Qz1f11.

Module Qz1f12.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzdef Qz4f5 Qz1c6 Qz1f0f Qz1c31 Qz1cfe Qz1f11 Qz182c Qz184b Qzd4 Qz3 Qz1 Qz150 Qz16a Qz4a Qze50 Qzcdf Qz127e Qz18 Qz177b Qz3b5 Qz1765 Qz9d Qz67 Qz2ac Qzef Qz55 Qzdee Qzcde Qz5 Qz8f2 Qz129f Qz173 Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=block_key_address bs.

Lemma key_catalog (s t:state 64 F):
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(beacon_key_buffer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52
M Pair RM Low ltac:(lia) L ltac:(lia) ltac:(right;lia) _ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply W;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.

Lemma catalog_operand (s t:state 64 F):mapped s ->operand_heap s t ->G s ->G t.
Proof.
intros M (Eq & D & B & W).
apply(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B);
[intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.

Theorem beacon_code_getter(s t:state 64 F)ret:
G s ->linked_code_cache s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(catalog_operand s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(catalog_operand s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))))). }
assert(Ce:linked_code_cache en tx kb)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(storage_key_range entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(key_catalog entry z Me (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre) PL Lo Hi After O BA Low Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx kb)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx kb)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(beacon_code_mark head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck) Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(catalog_operand mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End Qz1f12.

Module Qz1f13.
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
Import Qzd65 Qz185b Qz184f Qz1665 Qz1386 Qz16b5 Qz184e Qzd52 Qz1321 Qz9d Qzd5d Qze97 Qz5 Qz670 Qzc08 Qz159 Qzebc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem rollback_footprint_evm_buffer {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a (buf:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros (hp & old & fresh & warm & Layout) Low BsBuf Log Tx Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & _ & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
assert(Buf:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Away:segment_apart (n2w 88) (w2n bs+80-88) b len);[|unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- destruct(Ext h os fs ws Lay)as(G & _);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
unfold segment_apart;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem evm_buffer_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L (buf:word 64):
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n buf)32 ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(rollback_footprint_evm_buffer s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia) I)as Away.
exact(W a Away). }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
destruct(wfootprint_tables s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G) ltac:(now rewrite G) RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t hp top Pt(proj1 New))as E;subst top.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New (N.le_refl _) After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qz1f13.

Module Qz1f14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qzd65 Qzdef Qz6aa Qzd4 Qz4a Qz184 Qz1321 Qzdf7 Qz185f Qzed2 Qze97 Qz5 Qz670 Qzc08 Qz8f2 Qz159 Qzd60 Qzeed Qzebc Qz4f.
Open Scope N_scope.


Local Opaque evaluate guest_table.

Lemma sload_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr (kb:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n heap_limit ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory t a=memory s a) ->
account_block_key s bs addr ->account_block_key t bs addr.
Proof.
intros (h & old & fresh & warm & Layout) K88 Fit
(Lo & End) Gl Dom Byte W.
pose proof Layout as(H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Keep:forall hp q,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address q) ->truncate_row s hp q ->
heap_ptr_at t hp /\leaf_table_slot t bs 72(table_address q) /\truncate_row t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(reusable_address_unique s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- apply(truncate_row_segments s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a
(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len (or_introl(active_key_region bs pl rows n bo arr tx log builder)) Seg).
unfold contained_word,segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros [((hp & q & P & S & Tr & Size) & Low & High)|(hp & q & P & S & Tr & Size & Pos)];
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End Qz1f14.

Module Qz1f15.
Import Qz138d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c13 Qz1f12 Qz1f13 Qz1c31 Qz1cfe Qz1f11 Qz182c Qz1f14 Qz1c46 Qz8b7 Qzd4 Qz184e Qz4a Qzd52 Qz18 Qz177b Qzdf7 Qz1765 Qz9d Qz185f Qz5 Qz8f2 Qz129f Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma evm_catalog (s t:state 64 F)(kb:word 64):
mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)evm_key_name=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(beacon_key_buffer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32
M Pair RM Low ltac:(lia) L ltac:(lia) ltac:(left;lia) _ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply W;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_ [_ [_ [[_ Key] _]]]]];try rewrite frame_slot_offset by lia;try lia.
specialize(Key kb KH);lia.
Qed.


(* Before the cold update, the handler touches either the frame, the
   32-byte EVM operand buffer or the 52-byte composite storage key. *)
Lemma sload_buffer_step (x y:state 64 F)prior kbuf address lo items (kb:word 64):
let builder:=BuilderKeyBuffer buf in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped x ->G x ->R x ->FLOOKUP(globals head)evm_key_name=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory y a=memory x a) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52) ->
G y /\R y /\
(forall addr,account_block_key x bs addr ->account_block_key y bs addr) /\
forall ws cache,cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n heap_limit ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y /\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M
(conj Gl(conj D(conj B H))) Gx).
- exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After
(conj Gl(conj D(conj B H))) Rx).
- exact(evm_catalog x y kb M Gx PL KH K88 ltac:(lia) Before ltac:(lia) O BA Low Gl D B H).
- exact(evm_buffer_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)
Before After Gl D B H Rx).
- exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia) O BA Low Gl D B H).
- exact(key_buffer_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(sload_key_frame x y bs pl rows n bo arr tx log builder msg fence first addr kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
K88 ltac:(lia) Order Gl D B W).
- intros ws cache C;exact(cache_prefix_frame x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia) Order Gl D B W).
Qed.
End Getter.
End Qz1f15.

Module Qz1f16.
Import Qz1825 Qz1824 Qz1823 Qz44f.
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
Import asm.
Import Qzd65 Qzc09 Qz1c31 Qz182c Qz1d0a Qz6aa Qz107e Qz8b7 Qz6a8 Qzd4 Qz3 Qz2b5 Qz1 Qzd62 Qz1386 Qz4a Qz18 Qz1765 Qz143c Qzc0c Qzd5d Qzed2 Qz6f5 Qzefe Qz1829 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz181a Qzf83 Qz140e Qz159 Qzc06 Qz129f Qzd60 Qz8c5 Qzebc Qz10e4 Qz170a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_warm_catalog {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_set_owned s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M (proj1 Pair) Slot Tr Hs Q T K V Run)
as(Post & Words & _ & top & Hst & Grow).
pose proof Pair as((h0 & old & fresh & warm & Ptr & A & Lim & BsTx & TxEnd & FM & MF & FH & Bs & Ts & L1 & L2 & L3 & GrL & ND & Bounds) & Cat & P & h & st & H & Nx & Rst & Upper).
assert(h0=hp)by exact(heap_fold s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Names:forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)).
{ intros flag;exact(full_globals_sound (builder_index_name flag) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(destruct flag;vm_compute;reflexivity) s t _ (proj1 M) Run). }
pose proof(full_globals_sound (strlit "bal_accounts") _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run)as Ac.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Tr) Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec L3 Member)as(pre & item & post & Eq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(reusable_address_unique s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(warm_header_after_message s msg warm L3 (proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs (w2n fence-w2n bs) a);try lia;[|unfold contained_word;lia].
apply(proj1(apart_as_segments (fun b len=>b=bs /\len=w2n fence-w2n bs) r));[|split;reflexivity].
intros b len c k0 [-> ->] Seg;pose proof(reusable_table_start s hp r c k0 (proj1 Tr)Seg);unfold segment_apart;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q)
by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(nodup_app_distinct _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q (in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) C). }
split.
2:{ split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(key_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia) BsTx Ac (Names false) Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(instance_span s hp st b len (conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->reusable_instance_ready t top q).
{ intros q I;exact(proj1(proj1(runtime_group_data_frame s t hp top owns (old++fresh)
(reusable_rows_by_membership s hp owns _ _ (fun x J=>in_or_app _ _ _(or_introl J)) GrL)
Grow Dom Be (fun x b len a J=>Peers x J b len a)) q I)). }
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qz1f16.

Module Qz1f17.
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
Import Qzd65 Qz184c Qz184f Qz1d0a Qzd4 Qz3 Qz2b5 Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz1ba Qz18 Qz36e Qz1829 Qz5 Qz670 Qzc08 Qzf83 Qz159 Qzc06 Qzebc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma set_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.


Lemma warm_query_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
warm_query r hp key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(warm_query_owned s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)
as(Own & Keep & Mutable & stop & Ptr & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(set_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.

Lemma warm_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(warm_query_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret
M After Rows Slot Tr H (or_introl Q) T K V Run).
Qed.
End Qz1f17.

Module Qz1f18.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz6aa Qzd4 Qz3 Qz1 Qz1296 Qz184 Qz1321 Qz18 Qz185f Qzed2 Qz1829 Qze97 Qz5 Qzc08 Qzd60 Qz1294 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma warm_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r warm ->account_block_key s bs addr ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->account_block_key t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Gr & ND & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R & Apart).
assert(Peer:forall q,truncate_row s hp q ->leaf_table_slot s bs 72(table_address q) ->apart_from(instance_segments q)r).
{ intros q Row Slot.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(nodup_app_distinct _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx & Lo & Hi)|Heap].
- left;split;[|auto].
exact(set_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(set_keeps_heap_block_read s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End Qz1f18.

Module Qz1f19.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz8c3 Qzdef Qz6aa Qzd4 Qz1 Qz4a Qz1296 Qz184 Qz18 Qzdf7 Qz9d Qz185f Qzf19 Qz54 Qzed2 Qze97 Qz5 Qz670 Qzc08 Qz8f2 Qz6a5 Qz159 Qzd60 Qz1295 Qz8c5 Qzeed Qzebc.
Open Scope N_scope.


Local Opaque evaluate guest_table.

(* The 20-byte account address consulted on a miss is used separately from
   the 52-byte temporary key used for the transaction read index. *)
Lemma buffer_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
account_block_key s bs addr ->account_block_key t bs addr.
Proof.
intros (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
(Lo & End) Gl Dom Byte W.
assert(Keep:forall hp q,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address q) ->truncate_row s hp q ->
heap_ptr_at t hp /\leaf_table_slot t bs 72(table_address q) /\truncate_row t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(reusable_address_unique s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;split;[unfold heap_ptr_at;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite W;[exact(proj2 Slot)|]].
left;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- apply(truncate_row_segments s t hp actual Row Dom Byte).
intros b len a Seg [L U].
specialize(Away _ _ b len (or_introl(active_key_region bs pl rows n bo arr tx log builder)) Seg).
unfold segment_apart in Away;apply W;lia. }
intros [((hp & q & P & S & Tr & Size) & Low & High)|(hp & q & P & S & Tr & Size & Pos)];
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.

Lemma transaction_storage_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs addr ->mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->account_block_key t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked & Lo & Hi)|C].
- left;split;[|auto].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(heap_block_read_frame fin t _ _ Exit).
exact(transaction_set_keeps_heap_block_read en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(heap_block_read_frame s en _ _ Entry C) Member SlotE Me T K V Body).
Qed.
End Qz1f19.

Module Qz1f1a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzd65 Qz4f5 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1f0c Qz1c13 Qzd4 Qz3 Qz1 Qz150 Qz16a Qze50 Qzcdf Qz127e Qz1321 Qz18 Qz3b5 Qzdf7 Qzdf2 Qz9d Qz67 Qz2ac Qzef Qz54 Qz55 Qzdee Qzcde Qz5 Qz670 Qzc08 Qz8f2 Qz6a5 Qz159 Qz173 Qz8c5 Qzebc Qz4f.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Lemma cache_data_eq {F}(s t:state 64 F) ws row kb bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->cache_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma cache_code_key_frame {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_around_bytes x y (w2n(block_key_address bs))52 ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h & H & A & Cap & Low & Ready) & Clear & Gap & hp & old & fresh & warm & Layout & Sep)
(Lo & Hi) G D B W.
split.
- exists h;split;[unfold heap_ptr_at;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(cache_regions_frame x y h h ws item Ready (N.le_refl _) ltac:(now rewrite G) D B _).
intros b len a R C;specialize(Clear b len R);unfold contained_word,segment_apart in *;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Lim & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
assert(Py:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G;exact P).
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al (conj(N.le_refl _)Lim) ltac:(now rewrite G) ltac:(now rewrite G) D B _).
intros a [C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold contained_word in C;try lia.
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs) 64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold segment_apart in Away;lia.
Qed.

Lemma cache_code_mark {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:
cache_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
mapped s ->has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
cache_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp & item & Ptr & Slot & Row & Size & Older)M K Run.
pose proof Prefix as(_ & _ & _ & h & old & fresh & warm & (H & Al & Limit & _ & _ & _ & _ & _ & _ & TG & _) & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(returning_mark_read s t 40 "k" tx(table_address item)buf(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx 40=Word(table_address item))
by(change(gas_cell(state_frame en)tx 40=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(cache_frame_eq fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(cache_supported_set en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret
(cache_frame_eq s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) Member Field(truncate_row_frame s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem get_code_cache {F}(s t:state 64 F) ws row kb bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
cache_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(cache_data_eq s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(cache_data_eq s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(cache_code_key_frame entry z ws row kb bs pl rows n bo arr tx log builder msg fence first (cache_frame_eq en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(cache_code_mark u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf (cache_frame_eq z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck) Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(cache_data_eq mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End Qz1f1a.

Module Qz1f1b.
Import Qz137b.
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
Import Qz1f12 Qz1f11 Qz182c Qz184b Qz1c32 Qz1c46 Qz1f16 Qz1f17 Qz8b7 Qz1343 Qzef6 Qzf0c Qzd4 Qz3 Qz1385 Qzf18 Qz16a Qz1388 Qz1531 Qz138a Qz184e Qzde Qzd52 Qzf20 Qz18 Qzdf7 Qzdf2 Qz67 Qz40 Qz54 Qz6f5 Qze97 Qz5 Qzc08 Qz8f2 Qz6ac Qz1530 Qz6a5 Qzf83 Qzc06 Qz8f.
Import Qz1f18 Qz1f19 Qz1c4f Qz185f Qz1c13 Qz1f0a Qz1f0d Qz1f1a.
Import Qzefe Qz670 Qzd65 Qzd5d.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Lemma storage_warm_preserves {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\
G t /\R t /\
(forall addr,account_block_key c bs addr ->account_block_key t bs addr) /\
forall ws cache kb,cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(rows_frame_step z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(gas_cell e msg 160=Word(table_address b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Q:supported_set_key(table_address b)(array_order(table_arrays_at b))(array_capacity(table_arrays_at b))
(block_key_address bs)hp(table_bytes b)).
{ destruct WarmOrder as(A & B).
unfold load_table in B;unfold gas_cell in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(table_address b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(state_frame (leave_local c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b ((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(memory u2 ptr=memory c ptr).
rewrite(reusable_set_segment e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(apart_as_segments _ _)Sep _ _ Own) ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(beacon_warm_catalog head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge
Before Low ltac:(lia) ltac:(lia) (or_intror Field) Tb2 Hp Q T K V Run2).
- split;[|split].
+ apply(rows_frame_step u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(warm_set_rows e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry
(or_intror Field) Tb2 Hp Q T K V Run2).
+ intros addr Key.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
apply(account_block_key_frame_k u2 _ bs addr Final).
exact(warm_block_key e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (account_block_key_frame_k z1 e bs addr eq_refl Kz) Me T K V Run2).
+ intros ws cache kb Prefix.
pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix) Order G1 D1 B1 U1)as Cz.
apply(cache_frame_eq u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(cache_supported_set e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(cache_frame_eq z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl)) Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
End Qz1f1b.

Module Qz1f1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1f0d Qz1c13 Qz1cfe Qz182c Qz1c14 Qz184b Qz1d0d Qz1f15 Qz1c15 Qz1c32 Qz1c24 Qz1f1b Qz8b7 Qz3 Qz2b5 Qzf18 Qz1531 Qz1387 Qz184e Qz4a Qzde Qz11ff Qzd52 Qz1454 Qzf21 Qz18 Qzdf7 Qz9d Qz185f Qz1c4f Qz2ac Qz18e Qz31e Qz81 Qz54 Qz5 Qz1010 Qz8f2 Qz6ac Qz4f.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_prelude_call {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site f args ->before_storage_calls f=true ->
Qz81.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
G x ->R x ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y /\R y /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\
(forall addr,account_block_key x bs addr ->account_block_key y bs addr) /\
forall ws cache,cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold before_storage_calls in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(sload_calls_with_cold h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here (or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
destruct(storage_warm_preserves head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx (child_access_rows_frame x c fl ev a' b' eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Run)
as(Warm & Gy & Ry & Key & Cache).
split.
- exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia) Up)|split]]].
+ intros addr K;exact(Key addr(account_block_key_frame_k x c bs addr eq_refl K)).
+ intros ws cache K;exact(Cache ws cache kb(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n heap_limit ->memory y u=memory x u) \/
unchanged_around_bytes x y(w2n kb)32 \/unchanged_around_bytes x y(w2n(block_key_address bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(binding_heap x ev (strlit "stack_pop") args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame c y v(block_key_address bs)C Sx ltac:(pose proof(w2n_lt log);lia) Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1387.charge_lookup)as ->.
destruct(charge_gas_frame c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with (w2n heap_limit) in Start.
intros u H;apply W;intros ->;rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy & Ry & Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.

Theorem sload_prelude {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=storage_phrase /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,account_block_key h bs addr ->account_block_key u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (E & Gu & Ru & Sl & Cu & K).
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(rows_frame_step u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(account_block_key_frame_k u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj (fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:lexical_frame_calls (function_body guestFn_op_sload) h P before_storage_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(E & Gu & Ru & Sl & Cu & K).
destruct(sload_prelude_call head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low
Visit Call Allowed En Run E (All q u Visit) Gu Ru)as(Ez & Gz & Rz & Wz & Kz & Cz).
apply(Move z (state_frame z) eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite (Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(sload_before_get h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Calls At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(_ & Gx & Rx & Sl & Cx & Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End Qz1f1c.

Module Qz1f1d.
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
Import Qz137b Qz1bf1 Qz1d0d Qz1c11 Qz101e Qzd4 Qz3 Qz1 Qz1383 Qz1387 Qz4a Qzde Qze77 Qz18 Qz11fd Qz31e Qz81 Qz11fb Qz5 Qz1010.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma sload_target {F}(h x:state 64 F)ev cm target kb:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sload) h storage_phrase x ->
has_word x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(frame_record_room ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[function_body guestFn_op_sload body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(pop_call h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(u256_call x2 x3 _ _ kb (eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia) E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Px:gas_cell x3 ev 112=Word cm).
{ unfold gas_cell;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:gas_cell x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(balance_input x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 balance_target=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold has_word;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(lreach_lkeep (strlit "target") root _ _ _ ltac:(vm_compute;reflexivity)L) end.
lk;reflexivity.
Qed.

Lemma sload_address_entry {F}(x:state 64 F)target args p ls rt:
code x=guest_table ->has_word x(strlit "target")target ->
calls_here storage_phrase(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args p ls rt ->
p=read_storage_body /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T [_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold has_word in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold has_word;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End Qz1f1d.

Module Qz1f1e.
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
Import Qz1c13 Qz1ef7 Qz156a Qzd52 Qze97 Qz670 Qzc08.
Open Scope N_scope.

(* These ranges are independent of the two read-index insertions.
   cache_prefix supplies separation for all rows that can relocate. *)
Definition storage_cache_gap bs pl bo tx log msg (fence:word 64) L item:=
apart_from(fun b len=>
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=journal_bytes) \/
(b=log /\len=w2n fence-w2n log) \/(b=pl /\len=64) \/(b=bo /\len=72) \/
exists r,List.In r L /\instance_segments r b len)item.

Lemma storage_cache_gap_at {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
apart_from(storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_ & _ & _ & hp & old & fresh & warm & Lay & Sep) Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r & (hq & o2 & f2 & w2 & Lay2 & Ext & I) & Sg)]]]]|[A|[A|A]]];
try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(rows_unique s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(rows_unique s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(rows_unique s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len (or_intror Seg) Sg)as Away.
unfold segment_apart in *;tauto.
Qed.
End Qz1f1e.

Module Qz1f1f.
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
Import Qzd65 Qz184c Qz1574 Qz185b Qz182c Qz184f Qz182d Qz1860 Qz8b7 Qzd4 Qz3 Qz2b5 Qz1 Qz8d5 Qz1569 Qz1386 Qz184e Qzd52 Qz1ba Qz18 Qz185f Qz36e Qz54 Qz1829 Qz5 Qz670 Qzc08 Qz16da Qz134c Qz159 Qzebc.
Import Qzd5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma storage_block_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem storage_block_preserves {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->account_block_key s bs key ->
G s ->R s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t /\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (linked_mark_support en O tab key TargetE) T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep (n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold withdrawal_block_regions;do 5 right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(beacon_block_mark head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold has_word;exact K) Run)|].
destruct(checked_success_heap_growth (function_body guestFn_record_pre_state_read) s t hp (Some(panSem.Return result)) ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(block_mark_mutable s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_block_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz1f1f.

Module Qz1f20.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzdef Qz1f0a Qz1c09 Qz1f0d Qz1c13 Qz1574 Qz1575 Qz182c Qz182d Qz184b Qz1861 Qz1860 Qz8b7 Qzd4 Qz3 Qz17c Qz1 Qz8d5 Qz318 Qz18 Qzdf7 Qz185f Qz54 Qz5 Qzc08 Qzf79 Qz889 Qz8f2 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example setter_ws:keeps_key(strlit "ws")outside_state_init (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma cache_read_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
mark_slot s bs tx tab ->supported_mark s (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) tab key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(mark_tables s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post & Keep & _).
pose proof Tables as(hp & _ & _ & _ & H & Al & Lim & _).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow & Cap).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 M) setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.

Lemma transaction_storage_cache {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:
let builder:=BuilderKeyBuffer buf in
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->mapped s ->has_word s(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(cache_frame_eq fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(cache_read_set en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) Mark _ Me T Key V Body).
refine(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.

Lemma block_storage_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(cache_owns s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj Rq(conj(truncate_row_frame s en h r Entry Row)Q)). }
apply(cache_frame_eq fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(cache_read_set en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key (n2w 1) ret
(cache_frame_eq s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
(or_introl SlotE) (linked_mark_support en _ tab key TargetE) Me T Key V Body).
Qed.
End Qz1f20.

Module Qz1f21.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1c10 Qzd4 Qz3 Qz2b5 Qz1388 Qz1531 Qz4a Qz2c2 Qzde Qz1c23 Qz8b1 Qz11ff Qzf21 Qz18 Qzdf7 Qz36e Qze93 Qz81 Qz5 Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma startup_stack_above {F}(x z:state 64 F) ev rec floor:
frame_record ev ->floor<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->
startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros (_ & Roof & _) Gap Gk Mem (V & C & B & Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Lemma sstore_warm_stack {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:
mapped x ->frame_record ev ->startup_stack x ev rec ->
linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
Qz81.entry_call x(strlit "warm_storage_key")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->startup_stack z ev rec.
Proof.
intros M Fr Live (R & _ & Links) K Order En Body.
pose proof(proj1 M)as C.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
refine(startup_stack_above x z ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
- pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
M R' (proj1 Live) Fr Links K Order Body).
Qed.
End Qz1f21.

Module Qz1f22.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz16b Qz1c Qz6cc.

Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz1273 Qz135e.
Import Qz135f Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz1377 Qz1376 Qz1375 Qz1374 Qz670 Qz64c Qz6c0.
Import Qz1867 Qz3d1 Qz3b9 Qz136c Qz1279.
Import Qz1369 Qz1372 Qz136f.
Import Qz157c Qz4b7 Qz188a Qze93 Qze6f Qz1597.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd66 Qzddd Qz17c Qz17a.
Import Qz3c8.
Import Qz8c Qzd4.
Import Qze67 Qze68 Qz173 Qz31e Qze50 Qzdf7 Qz120 Qzdb Qze1.
Import Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc.
Import Qze73 Qze71.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25.
Import Qzf26.
Import Qz1598 Qz1599.
Import Qz1888 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec.

Import Qz1576 Qzdde Qze6c.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz2c0.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qz1596 Qze91.
Import Qze72 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.
Import Qz1887 Qz1867 Qz136f Qz1374 Qz136c Qz670 Qze66 Qze6e Qzf23 Qze6d Qz3ab Qz159 Qz1369 Qz1372 Qz4b7 Qze93 Qze6f Qz1597 Qz4c4 Qz4c0 Qzf24 Qz473.
Import Qz190 Qz4c6 Qz8b1.
Import Qze63 Qz3c9.
Import Qz1894 Qz1377.
Import Qz15b0 Qz1784 Qz1981 Qzf0d.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982 Qz1895 Qz1279.

Import Qz1b28 ProtectedGlobal Qz1b29 Qz1983 Qz1984 Qz1b27 Qz1b35 Qz1b36.
Import Qz75 Qz12c1 Qz63 Qz188e Qz189f Qz188c Qz189c Qz1375 Qz1376.
Import Qz1b34 Qz1b2b Qz2b5 Qz2c8 Qz1577 Qz1b26 Qz165e Qz4f Qz2ef Qz67 Qz19d2 Qz1011 Qz4f5 Qz479 Qz18 Qz1b33 Qz1b2a Qz18b4 Qz1ac0 Qz8f Qzfbb Qz123d Qz1010 Qz477 Qz55 Qz1af7 Qz189e Qz1893 Qz188f Qz188b Qz1899 Qz1abc Qz1b1e Qz1b16 Qz49.
Import Qzf98 Qz4a Qz127b Qze6a Qz2ac Qze3 Qz4b5 Qz1b25 Qz1b1d Qz1889 Qz188a.
Import SourceSemantics.
Import Qz1b38 Qz1a9 Qz165f Qz1b42 Qz2ee Qze63 Qz18a0 Qz1893 Qz3c9 Qz54 Qz15b0 Qz1981 Qz10.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz86c Qz1cb.
Import Qz6f5 Qz1881.
Import Qz1b49 Qz50 Qz48b Qz3c6 Qz2b5 Qz3d2 Qzd7b Qze68 Qz12d2 Qz1b47 Qz48c Qz1ca Qz1984 Qz1af7.
Import Qze50 Qz189e.
Import Qz1c6.
Import Qz1b27 Qz12c1 Qz63 Qz127b Qz1ac0 Qz872 Qz1cc Qzfcc Qz1a8 Qz1197 Qz4f5 Qze89 Qz491 Qz1abc Qz1b1e Qz2c8 Qze6a Qz479 Qz51 Qz9d Qz17d Qz165e Qzf98 Qz1010.
Import Qz1b4d Qz1b4b Qze0 Qzf57.

Import Qz1b4e.

Import Qz4bf Qz4c4.
Import Qz6ff Qz4ef.
Import Qz415 Qz16d.
Import Qz1ca Qz5c Qz1cb.
Import Qzfc Qz56 Qz4ee Qzf7 Qz67 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qz14a Qze4a.
Import Qze4e Qze49.

Import Qz1b4f Qze01 Qz1b50.
Import Qz12d4.
Import Qz1af7.
Import Qz1b54.
Import Qz1b56 Qz1ac0 Qze0.
Import Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.

Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.
Import Qz4bc Qzd1 Qzdd Qz4b9 Qz51.
Import Qzf06.
Import Qz1305 Qz1303.
Import Qz1b44 Qz48b Qz3c6 Qzd0e.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qze99 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzf55 Qzc08 Qzc06 Qze96 Qzebc.
Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz1369 Qz1279 Qz170f.

Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz8b4 Qz4e8.

Import Qz1883 Qz1885.
Import Qz1890 Qz1892.
Import Qz1898 Qz5f7 Qz5d5 Qz189a Qzf46 Qz450 Qzf Qz23 Qz2e5.
Import Qz60b Qz1874 Qz1882.
Import Qz18a4 Qz195a.

Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz68 Qz704 Qze72 Qzd7b.

Import Qzd78 Qzf5e Qz165f Qze75 Qza1 Qzf3 Qz4d Qz4a.

Import Qzf56.
Import Qz8f Qz88c.

Import Qz1d1 Qz1d2 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1b5d Qz1b62 Qz172f Qze86 Qz136c Qz197f Qz172e.
Import Qz1b63 Qz18bd Qz3dc Qz2ac Qz1980 Qz10ff.
Import Qz1b42 Qzf6b Qz86c Qz2c0.
Import Qz1b68 Qz8b1.

Import Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz4f.
Import Qz1895 Qz1897 Qz1894 Qz1372 Qze6f Qz4b7.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1582 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qze63 Qz3c9 Qzc Qz10.
Import Qz159b Qz159a Qz1596 Qz1597.
Import Qz1889 Qz1881 Qz6f5.
Import Qz188b.
Import Qz9d Qz1867 Qz3ab Qz159 Qz188a.
Import Qz18a0 Qz1957 Qz1959 Qz1893 Qz1b9 Qz189e Qz1899 Qz188f Qz1958.
Import Qz1b65 Qz1375 Qz1376 Qz188c Qz136f Qz1377 Qz670 Qz188e.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz872 Qz1cc Qz479 Qz189f Qz63.

Import Qz1b67.

Import Qz1b4c Qz491 Qz48e Qz48f Qz490 Qz4f5 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b26 Qz1b4a Qz1bee Qz1b49 Qz712 Qz12d2 Qz1c.

Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qzd4.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz54 Qz40.

Import Qz473.
Import Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.


Import Qz1beb Qz1b51 Qz1b4d Qz1bec Qz1bed Qzf0 Qz1c6 Qz3de Qz1c7 Qze50.
Import Qz1bef Qz1c19 Qz1c1b Qz498.
Import Qz12c1 Qz127b Qze93.
Import Base.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qze0 Qzc Qz10 Qz11 Qzc7 Qz80 Qzcf Qz106.
Import Qz1cc Qzf7 Qz1c7.

Import Qz1bec Qz1c19 Qz1c1b Qz1c1d Qz1b26.
Import Qz67d.

Import Qz1c29 Qz1bef Qz12d2 Qz1c1f Qz1c2a Qz1c1e Qz1c20 Qz1bed.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import words alignment.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzd5d Qze99 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import SourceSemantics Parameters.
Import Qz2f2 Qz197 Qz12ac Qz455 Qz129b Qz12ab Qzd6f Qzdda Qzcee Qzd14.

Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz450 Qz44f Qz23 Qz12a0 Qz64 Qzbfc Qz906 Qze3 Qz12ab Qzab5 Qz1e Qz173.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz67.

Import Qz1c6 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54.
Import Qz8d5.
Import Qz663 Qzc07 Qz662.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.

Import Qzefe.
Import Qze19.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qz8f2 Qz1287 Qz1280 Qz127e.
Import Qze1c.

Import Qz1296.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qzeb2.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a.
Import Qz2f2.
Import Qz319 Qz31a Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qz159 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz1982 Qz189c Qz1984.
Import Qz15b0 Qz1279 Qzddd.
Import Qz4f Qz2ef Qz19d2 Qz1b26.
Import Qz1011.
Import Qz1b1d Qzf98 Qz1abc Qz49.

Import Qz7 Qz74d Qz74e Qz757.
Import Qz17c Qz159b Qz159a Qz159d Qzf07 Qzf0a.
Import Qzf46 Qz5d5 Qz1e.
Import Qz1981 Qz1b42.
Import Qz1beb Qz1b4d Qz1be7 Qz1be6 Qz186f Qz31b Qz1b67.
Import Qz472 Qz46f.
Import Qz1c18 Qz1bec Qz1bed Qz1c17.
Import Qz173 Qz47f Qze75 Qz2c Qz480 Qz470 Qze3 Qz899.
Import Qz872 Qz1cc Qz2c8 Qz71b Qz3d1 Qz1a9 Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz2e2 Qzf2 Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1959 Qz1b6e Qz1311 Qz1375.
Import Qz1afe Qz1957 Qz189f.
Import Qz1aea Qz1ae9.
Import Qz1958 Qz1b66 Qz1b68.
Import Qz1afa Qz1b4.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010 Qz54.
Import Qz1b56 Qzfc.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c7.
Import Qzeb.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd.
Import Qz3e1.



Import Qz3e2 Qz327 Qz60a Qz469.

Import Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1373.

Import Qz136e.
Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz3c8 Qz3db Qz8b3.
Import Qz15b0 Qzddd.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz157 Qz167 Qz80 Qz12f.
Import Qz154 Qz156 Qz152 Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a.

Import Qz50f Qz5b1 Qz5b0.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz6ba.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Qz50e Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz515.
Import Qzeb7 Qzeb8.
Import Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qz5ae Qzed4.
Import Qzcd5.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qzf2f Qzf30 Qzf32 Qz620 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz1893 Qzf31.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2 Qz491.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qz1312 Qz476.
Import Qz1af8 Qz152b Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz625 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1659 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.


Import Qz610.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.

Import Qze5c Qz1870 Qz3e4 Qz321 Qz326.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qze34.
Import Qz8b4 Qze63 Qz473 Qz3df Qz49f.
Import Qz18ac Qz60d Qz60c Qz477.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz6b4 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0.
Import Qz188c Qz189f Qz188a Qz60b.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qzdf5 Qze19 Qz8b8 Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz3ab Qz333 Qz3ac Qz6ac Qz628 Qz6ad Qz876 Qz877.
Import Qz32b Qz88f Qz173 Qz7 Qz55 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7.
Import Qz2db Qz2ac Qz453 Qz8d4 Qz6a6 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz1c Qz712 Qz1ca Qz1d2.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz2b5 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzdbc Qzf55 Qzf62.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872.

Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.

Import Qzf6f Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf89.

Import Qzf90 Qzf8b.
Import Qze67 Qzf92 Qz150.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.
Import Qz1da Qz10 Qzc Qz1b0 Qz1a9 Qz1b3.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qze1.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.
Import Qz3 Qz1 Qz4d Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz18.

Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qzc0c Qz54 Qz6a4 Qz159 Qzd60 Qz8c5.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc.
Import Qzf27 Qze93.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1304.
Import Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f.
Import Qzf46 Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qzf26 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Import Qzeff Qzf79 Qz1c4d Qz1cf9.
Import Qzf76 Qzeed Qzc08 Qz670 Qz8b1.
Import Qz679 Qz1c6 Qz906 Qz18e Qz184 Qz8c.
Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88.
Import Qz1296 Qz1299 Qzf19.
Import Qz8f2 Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1c23 Qz189e Qz12c1 Qz127b Qz188f Qz188b.

Import Qzd70.
Import Qzd65 Qzd62.
Import Qz14b Qze98 Qze9b Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Import Qze9c Qzebd Qzec2 Qz158 Qzeb3 Qzebc.
Import Qzed2 Qzef6 Qzf00 Qz6f5.
Import Qz1c3a Qzf0d Qz1524 Qz1556 Qz1466 Qz1844 Qz6a5.
Import Qzf51 Qz1551 Qz1566 Qz1560 Qz1538.
Import Qz155d Qz16ea Qz1ba Qzd52 Qz1561 Qz153f Qz1522.
Import Qz318 Qz36d.
Import Qz8a9 Qz48e Qz48f.
Import Qz81 Qze0 Qzfc Qz5 Qz31e.
Import Qz60e Qz611 Qz4e8.
Import Qz717 Qz186e.
Import Qz123e Qze3 Qzde.
Import Qz630.
Import Qz1c2b Qz1cfa Qz152f Qz1c2d Qz1c5b Qz1cfb Qze05 Qz1197 Qz186f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma htab_set_frame_keys {F}(x z:state 64 F) r:panSem.code x=guest_table ->evaluate(function_body guestFn_htab_set,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(full_globals_sound k _(preserves_key_sound k 7)(function_body guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.

(* warm_address returning keeps banks and buffer, from the warm-table seeds at its entry:
   the table pointer at ev+168, a truncate row for it, the heap pointer below heap_limit, and heap_limit<=rec. *)
Theorem warm_address_light {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(arbitrary_key_set_high en fin hp r addr(n2w 1)rv(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(htab_set_frame_keys en fin _(proj1 Men)SetCall)as G.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(high_keys_banks o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
exact(qbb_frame o fin t ev rec FrT(conj Bf Pf)).
Qed.


(* get_account returning keeps banks and buffer, given the account key phase seeds, scratch_ptr=sp in [scratchStart,rec],
   and the release/pair seeds with the actual clock cutoff lower<=clock z. *)
Theorem get_account_light input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(get_account_high_k input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(high_keys_banks o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Lemma warm_address_no_evm {F}(s t:state 64 F) ex:
panSem.code s=guest_table ->evaluate(function_body guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(function_body guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)_ Ck s t ex C Run).
Qed.

(* The warm-table seeds at an actual warm_address entry state. *)
Definition warm_seeds {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\gas_cell x ev 168=Word(table_address r) /\
truncate_row x hp r /\heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\has_word x(strlit "addr")addr /\w2n heap_limit<=w2n rec.

(* warm_address invocations keep banks and buffer, given the seeds at each actual entry. *)
Lemma warm_inv_light {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->Qz81.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
preserves_invocation root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_light(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


(* The warm seeds from the runtime tables, the frame's child access rows (any floor) and its two table links. *)




(* The get_account runtime seeds at an actual entry state. *)
Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\account_key_phase true en tx key /\has_word en(strlit "addr")key.

(* get_account invocations keep banks and buffer, given at each actual invocation: the entry reached from start,
   the actual clock cutoff at its end, and the runtime seeds; EvmErr is impossible (dispatch_nonfee). *)
Lemma get_account_inv_light input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped start' ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->Qz81.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached Qz1e.entry_call start(function_body guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(get_account_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


(* A call site's callee entry is a child of the site. *)
Lemma call_site_child {F}(x:state 64 F) site f args p ls rt:
calls_here site f args ->Qz81.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.

(* Anchor: an invocation inside a prefix fragment of a handler body reached locally from the actual dispatch run
   ends at or above the dispatch cutoff, and its callee entry is reached locally from the dispatch. *)
Lemma cut_invocation_anchor {F}(a u e x z:state 64 F) mark body site f args p ls rt r lower:
reached frame_dispatch_call a body e ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
reached(before_mark mark body)e site x ->calls_here site f args ->Qz81.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
lower<=clock z /\reached frame_dispatch_call a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
assert(Rp:reached frame_dispatch_call a p(set_locals ls(dec_clock x)))
by exact(reached_child _ _ _ _ _ _ R'(call_site_child x site' f args p ls rt H' Enter)).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End Qz1f22.

Module Qz1f23.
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
Import Qz1f12 Qz182c Qz184b Qz1c32 Qz1c46 Qz1861 Qz1c11 Qz1c0f Qz8b7 Qz3 Qz1 Qz150 Qz16a Qz1531 Qz184e Qz11ff Qzd52 Qz18 Qzdf7 Qz54 Qz5 Qz1010 Qz8f2 Qz6ac Qz1530 Qz8f.
Import Qz1f19 Qz1c4f Qz185f Qz1388 Qz1385 Qz1f11.
Import Qz1f20 Qz1c13 Qz1f0d Qz1f1a.
Import Qz1f21 Qz1c10 Qzde Qze93 Qz1f22 Qz2ac Qz14fd Qz4f Qz81 Qz31e.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
(forall ev rec,frame_record ev ->startup_stack c ev rec ->startup_stack mid ev rec) /\
has_word mid(strlit "addr")addr /\account_block_key mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(block_key_address bs)+52<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Site))as Mx.
destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:Qz81.entry_call x1(strlit "htab_set")xs b2 ls2 rt2) end.
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Mark))). }
pose proof(get_storage_rows c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order (N.le_refl _) (N.le_refl _) Site (conj eq_refl eq_refl)(or_introl eq_refl) Enter)as Ready.
refine(startup_stack_above c (set_locals (locals x1) y) ev rec scratchStart Fr (proj1 Fr) _ _ Stack).
+ intros key I.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Enter Qz1531.hset_lookup)as ->.
exact(eq_trans(htab_set_frame_keys (set_locals ls2(dec_clock x1)) y _ (proj1 Mx) E key I)
(f_equal (fun gs=>FLOOKUP gs key) G1)).
+ intros a High;exact(eq_trans(selected_mark_high x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
exact(transaction_storage_block_key x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(account_block_key_frame_k z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qz1f23.

Module Qz1f24.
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
Import Qz1c6 Qz1c11 Qz3 Qz1 Qz150 Qze0 Qz67 Qz1067 Qz81 Qz54 Qz679 Qz5 Qzc3 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit := (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup := (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss := (Seq record_call after_storage_mark).

Lemma skip_missed_lookup {F} root (start s t:state 64 F) tail val:
reached root start (Seq hit tail) s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s (Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.

Theorem storage_read_split {F} root (start s t:state 64 F) addr val:
reached root start read_storage_suffix s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(read_storage_suffix,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(storage_lookup_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(skip_missed_lookup root start after last (Seq lookup(Seq hit miss)) val Post Tail)as[Same|(Visit0 & More)].
{ left;exact(eq_trans Same Frame). }
destruct(returning_sequence lookup _ _ _ _ eq_refl More)as(step & Call & Next).
assert(Visit1:reached root start (Seq hit miss) step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:state_frame step=state_frame s /\has_word step(strlit "addr")addr).
{ destruct(assignment_call _ _ _ _ _ Call)as(vv & pc & ll & sh & v2 & u & _ & Lk & R & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(storage_lookup_return_frame (set_locals ll(dec_clock after)) u v2 C0 R) Frame)|apply bind_other;[discriminate|exact K]]. }
destruct Data as(Frame2 & K2).
destruct(skip_missed_lookup root start step last miss val Visit1 Next)as[Same|(SeqVisit & Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(returning_sequence record_call _ _ _ _ eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call step before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz81.entry_call step (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K2|auto]]]]].
Qed.
End Qz1f24.

Module Qz1f25.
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
Import Qz182c Qz184b Qz1c32 Qz1f1f Qz1c11 Qz1f23 Qz1f24 Qz8b7 Qz3 Qz1 Qz184e Qzd52 Qz18 Qzdf7 Qz185f Qz2ac Qz1067 Qz630 Qz81 Qz54 Qz5 Qz1010 Qz8f2 Qz6ac.
Import Qz1c4f.
Import Qz1f20 Qz1c13 Qz1f0d Qz1f1a.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_joint {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & _ & A & Km & Cm & Gm & Rm).
apply(Move last t Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ last Exit).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End Qz1f25.

Module Qz1f26.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Theorem registered_storage_outer_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 32=Word aw ->indexed_row_key s aw addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 32=Word aw)by(change(gas_cell(state_frame en)tx 32=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 32 20 24 8).
assert(InSpec:List.In spec tx_rows)by(right;right;right;left;reflexivity).
pose proof(registered_indexed_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(registered_scan_packet_view en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(bound_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words).
split;[exact(registered_scan_tables_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End Qz1f26.

Module Qz1f27.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz1f26 Qz1067.
Import Qz178e Qz17f1 Qz17ee Qz170b Qz1782.
Theorem full_registered_storage_getter {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer rv (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
let post:=fun u v=>(tables v /\index_message_separation v msg) /\index_scan_observations u v tx wanted in
mapped s ->tables s ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 32=Word outer ->indexed_row_key s outer addr ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall u v,reached(function_body guestFn_get_pre_tx_storage)s after_storage_mark u ->has_word u(strlit "addr")addr ->
tables u ->index_message_separation u msg ->evaluate(after_storage_mark,u)=(Some(panSem.Return rv),v) ->post u v) ->
evaluate(function_body guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->post s t.
Proof.
intros owns tables post M I Sep A Slot Row Wc Suffix Run.
assert(Frame:forall u v,state_frame v=state_frame u ->tables u ->tables v).
{ intros u v E;apply registered_scan_tables_frame;exact E. }
destruct(storage_lookup_frame_reached_read _ s s t addr rv (reached_root _ _) (proj1 M) A Run)
as[E|(en & fin & before & last & v & Site & Entry & Key & Mark & Back & Local & Reach & Tail & Exit)].
- exact(conj(conj(Frame s t E I)(index_separation_same_frame s t msg E Sep))(scan_observations_same_frame s t tx wanted E)).
- assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Entry).
pose proof(Frame s en Entry I)as Ie.
assert(Se:gas_cell en tx 32=Word outer)by(change(gas_cell(state_frame en)tx 32=Word outer);now rewrite Entry).
assert(Re:indexed_row_key en outer addr)by(change(indexed_row_key(state_frame en)outer addr);now rewrite Entry).
pose proof(proj1(registered_storage_outer_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer v Me Ie Key Se Re Mark))as Tf.
pose proof(registered_read_mark_separation en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie(index_separation_same_frame s en msg Entry Sep)Key Mark)as Sf.
destruct(registered_read_mark_fields en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie Key Mark)as(Fields & Words).
assert(Obs:index_scan_observations en fin tx wanted).
{ split;[exact Fields|intros a W;destruct(Wc a W)as(b & len & O & Cell);exact(Words b len a O Cell)]. }
destruct(Suffix before last Reach Local(Frame fin before Back Tf)(index_separation_same_frame fin before msg Back Sf)Tail)as((Tl & Sl) & Ol).
split;[exact(conj(Frame last t Exit Tl)(index_separation_same_frame last t msg Exit Sl))|].
eapply scan_observations_trans;[exact(scan_observations_same_frame s en tx wanted Entry)|].
eapply scan_observations_trans;[exact Obs|].
eapply scan_observations_trans;[exact(scan_observations_same_frame fin before tx wanted Back)|].
eapply scan_observations_trans;[exact Ol|exact(scan_observations_same_frame last t tx wanted Exit)].
Qed.
End Qz1f27.

Module Qz1f28.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz6ad Qz1784 Qz11d9 Qzc49 Qzad2 Qz17c.
Import Qz11bd Qz171c Qz1052 Qz1049 Qz1e.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd62 Qzd65 Qz171c ProtectedGlobal Qz2ac Qz4a Qz1785 Qz1786 Qz16af Qz178e Qz170b Qz178f Qz15bc Qz114b.
Import panLang.
Import Qz1ef6 Qz1077 Qz1073 Qz1067 Qzab6 Qz927 Qz31b Qzc54 Qz1e Qz88f Qz44f Qz330 Qzc88 Qz31e Qz2db.
Import Qz450 Qz23 Qz8e9 Qz5d5 Qz455 Qz2f2.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qz17c.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute; reflexivity. Qed.
End Qz1f28.

Module Qz1f29.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz6ad Qz1784 Qz11d9 Qzc49 Qzad2 Qz17c.
Import Qz11bd Qz171c Qz1052 Qz1049 Qz1e.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd62 Qzd65 Qz171c ProtectedGlobal Qz2ac Qz4a Qz1785 Qz1786 Qz16af Qz178e Qz170b Qz178f Qz15bc Qz114b.
Import panLang.
Import Qz1ef6 Qz1077 Qz1067 Qzab6 Qz927 Qz31b Qzc54 Qz1e Qz88f Qz44f Qz330 Qzc88 Qz31e Qz2db.
Import Qz450 Qz23 Qz8e9 Qz5d5 Qz455 Qz2f2.
Import Qz1f27 Qz1f28 Qz1458 Qz8b8.
Import Qz1eeb Qz11cf Qz11c8 Qz1073 Qz11c2 Qzc0d.
Theorem cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->witness_cache_after_workspaces start ws ->
witness_storage_cache s hp ws item ->apart_from X item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->storage_cache_sites s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(initialized_decoder_cache_sites start s X lower M (declaration_base _ _ _ D) U Pair Root Cut(path_mapped _ _ _ _ M Root) _).
intros cache Path.
destruct(storage_cache_entries input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h & P & C).
exists ws,(table_address item);split;[pose proof(proj1 Work);change(w2n sponge_frontier)with 2701132496 in *;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End Qz1f29.

Module Qz1f2a.
Import Qzc08 Qz8e9 Qz927.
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
Import Qz1c13 Qz182c Qz1f1e Qz1c11 Qz1f25 Qz1ef7 Qz8b7 Qz3 Qz1 Qz44f Qz184e Qzd52 Qze2e Qz18 Qzdf7 Qz185f Qz2ac Qz5d5 Qz1067 Qz81 Qz11c8 Qze3 Qz5 Qz1e Qz8f2 Qz1f29 Qz6ac Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(storage_read_joint head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_joint input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib) _ _ Read End).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz1f2a.

Module Qz1f2b.
Import Qz8e9 Qz927 Qzc08 Qz1ef7.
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
Import Qz1f0d Qz1c13 Qz182c Qz184b Qz1f1c Qz1f1d Qz1c32 Qz1f1e Qz1f2a Qz105f Qz8b7 Qzd4 Qz3 Qz44f Qz184e Qzde Qzd52 Qzf21 Qz18 Qzdf7 Qz185f Qz1c4f Qz2ac Qz5d5 Qz31e Qz81 Qz11c8 Qze3 Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_sload_get input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz81.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End Qz1f2b.

Module Qz1f2c.
Import Qzd65 Qzd62 Qzd5e.
Import Qz670.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qze71 Qze6b Qz4f5 Qz1f13 Qz1bf8 Qz1cfe Qz1c32 Qz1c24 Qz1c47 Qz1c27 Qz1c26 Qz1aa4 Qzd4 Qz3 Qz2b5 Qz1387 Qz184e Qz4a Qz2c2 Qzde Qz1c23 Qz8b1 Qz11ff Qzd52 Qz473 Qz1019 Qz18 Qzdf7 Qz1aee Qze89 Qz2ac Qz123e Qz1024 Qze93 Qz81 Qz55 Qz1483 Qz1701 Qze3 Qz5 Qz1238 Qz1010 Qz1e Qz1577 Qz8f2 Qz6ac Qz159 Qz4f.
Import Qz1c48 Qz1c31 Qz181c Qz107e Qz1576 Qzd5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma transient_stack {F}(s t:state 64 F)ev rec:
frame_record ev ->startup_stack s ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->startup_stack t ev rec.
Proof.
intros (Lo & Roof & _) (V & C & B & Stack) Gk Mem.
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Definition tstore_word bs pl rows n bo arr tx log builder fence first (kb:word 64) a:Prop:=
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) /\
~(w2n log<=w2n a<w2n log+journal_bytes) /\
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\contained_word b len a.

Lemma tstore_record_word bs pl rows n bo arr tx log builder fence first kb a:
w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n fence ->
contained_word tx 72 a \/contained_word fence (w2n first-w2n fence) a ->
tstore_word bs pl rows n bo arr tx log builder fence first kb a.
Proof.
intros Low B Hi Order Room W.
assert(Bound:w2n tx<=w2n a)by(unfold contained_word in W;lia).
split;[right;lia|split;[right;lia|split;[lia|]]].
destruct W as[T|F].
- exists tx,72;split;[left;right;split;reflexivity|exact T].
- exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|exact F].
Qed.

Example stack_storage_key:forallb(preserves_key (builder_index_name true) 7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem tstore_rows {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r:
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
Q t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\startup_stack t ev rec.
Proof.
intros Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B (Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(beacon_pair_then h x y bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj Rows(conj (beacon_pair_frame h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj (fun _ _=>eq_refl) Live))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(beacon_key_buffer x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Pair RM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_introl Kgap) _ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At (Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz1238.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1024.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ exact(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_then x en z bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame x en bs pl rows n bo arr tx log builder msg fence first eq_refl) PairEn)).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz1f2c.

Module Qz1f2d.
Import Qz8e9 Qz927 Qz1ef7 Qzc08.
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
Import panLang.
Import Qze71 Qze6b Qz4f5 Qz1c13 Qz1f12 Qz1bf8 Qz1bf7 Qz1bf4 Qz1cfe Qz1c48 Qz182c Qz1d0d Qz1f15 Qz1f2b Qz1c28 Qz1f1c Qz1c32 Qz1f1e Qz1c24 Qz1f2c Qz105f Qz8b7 Qzd4 Qz3 Qz2b5 Qz189e Qz44f Qz184e Qzde Qzd52 Qz473 Qzf21 Qz18 Qz186f Qzdf7 Qz1aee Qze89 Qz185f Qz2ac Qz5d5 Qz123e Qz81 Qz11c8 Qz55 Qz1701 Qze3 Qz5 Qz1010 Qz1e Qz1577 Qz8f2 Qz6ac Qz159 Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_sload_joint input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\R t /\bank_words h t ev rec /\metered_stack h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun y=>G y /\R y).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte (Gx & Rx).
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2 Post)(conj Bank Meter))). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj Gh Rh) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj Gx Rx)).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _).
exact(conj Gz Rz).
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(beacon_sload_get input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & _).
exact(conj Gz Rz).
Qed.
End Qz1f2d.

Module Qz1f2e.
Import Qz1ef7 Qzc08 Qze2e.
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
Import Qz1f08 Qz1f0d Qz1c13 Qz1bf4 Qz182c Qz1822 Qz184b Qz1f0e Qz1eea Qz1f2d Qz1f1c Qz1c32 Qz1f1e Qz1ee9 Qz1d25 Qz1d26 Qz1d24 Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1899 Qz138b Qz1529 Qz1527 Qz44f Qz184e Qz1a9 Qzde Qz1aac Qzd52 Qz138f Qzf21 Qz18 Qz185f Qz1c4f Qz2ac Qz5d5 Qze93 Qze1 Qz8c7 Qz81 Qz8b8 Qz11c8 Qz55 Qze3 Qz138e Qz5 Qz1010 Qz1e Qz8f2 Qz6ac Qz1631.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
End Qz1f2e.

Module Qz1f2f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd4 Qz3 Qz1 Qz881 Qzbc6 Qz44f Qz4a Qz23 Qz6ad Qz876 Qz44a Qz18 Qz883 Qz81 Qz88f Qz3ab Qz5 Qzbf6 Qzbf7 Qzbf4 Qzbec Qzbed Qzbf8 Qzd2a Qz1e Qz173 Qz8f Qz63 Qz11c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Lemma setup_world_above_floor {F}(s u:state 64 F)high:
mapped s ->guest_arenas s ->allocated_through high(globals s) ->reached code_database_tail s initialized_attempt_tail u ->
exists ws,FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\high<=w2n ws.
Proof.
intros M A Floor Path;rewrite state_setup_shape in Path.
destruct(setup_suffix (panLang.Call(Some(None,None))(strlit "state_init")state_setup_args) after_state_setup s initialized_attempt_tail u eq_refl (proj1 M) eq_refl Path eq_refl)as(z & Init & Rest).
pose proof(setup_tail_state z u (proj1(mapped_preserved _ _ _ _ Init M))Rest)as <-.
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock s))mid val M A Call)
as(hp & ws & bs & item & _ & _ & _ & _ & _ & In & Cache).
destruct Floor as(ptr & H & Low & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ws))in In.
rewrite In in H;injection H as <-.
exists ws;exact(conj(proj1 Cache)Low).
Qed.

Theorem initialized_payload_world input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
exists pl ws,has_word u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\w2n pl+136<=w2n ws.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_withdrawal_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_world_above_floor z u _ Mz Az Fz Rz)as(ws & Wstate & Wfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
exists pl,ws;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[exact Wstate|lia].
Qed.
End Qz1f2f.

Module Qz1f30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc75 Qz1ef9 Qz1f2f Qz17c Qz1 Qz44f Qz23 Qz1628 Qz8ea Qzc76 Qz1629 Qz162d Qz162c Qz3b8 Qz4f9 Qz18 Qz2ac Qz5d5 Qz362 Qze1 Qzd3b Qz81 Qzd3a Qz5 Qz162b Qz1e Qzc49 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import extra.

Definition payload_world {F}(s:state 64 F)(pl:word 64):=
exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n pl+136<=w2n ws.

Lemma header_payload_world input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
payload_world h pl.
Proof.
intros D start Root S Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & At & Path).
destruct(setup_transaction_spans_before_block input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data st h payload arr n (path_code _ _ C _ _ At) P Arr Count ltac:(lia) Path)as(_ & Mem & G & _ & _ & Loc).
unfold has_word in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
destruct(initialized_payload_world input ctxt s0 k st D At)as(p & ws & Hp & W & End).
unfold has_word in P,Hp;rewrite P in Hp;injection Hp as <-.
exists ws;rewrite G;auto.
Qed.

Theorem returned_payload_world input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->reached Qz1e.entry_call start header_binding h ->
Qz81.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\has_word h(strlit "si")si /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\payload_world fin pl.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached Qz1e.entry_call start payload_header_body en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(initialized_header_transaction_spans input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:has_word en(strlit "si")si)by(exact(ProofBatch0071.Qz162c.header_parameter h _ _ _ _ _ _ si (proj1(path_mapped _ _ _ _ M To)) Fn Lookup)).
destruct(header_transaction_spans_before_block input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Obj Other) Front ltac:(lia) SiOrder Prior Saved Run Time)).
- destruct(header_payload_world input ctxt s0 k h si pl D To Si Obj)as(ws & W & End).
exists ws;rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run).
exact(conj W End).
Qed.

Theorem hash_payload_world input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock site ->
reached Qz1e.entry_call start block_hash_allocation site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\has_word site(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\payload_world site pl.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route (proj1 M) Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(installed_binding_edge [seq_second] header_buffer_mark _ _ _ _ _ block_hash_allocation h b header_hash_binding_route (proj1(path_mapped _ _ _ _ M To)) Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M To)) Fn Look)as ->.
destruct(returned_payload_world input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To (ex_intro _ vs (conj Args(conj Look Tick))) Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & World).
exists si,pl,hdr;split;[exact Block|].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj World)))].
Qed.
End Qz1f30.

Module Qz1f31.
Import Qz1ef8.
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
Import Qz1c5b Qzd65 Qz1ef9 Qz1c09 Qz1c13 Qz1822 Qz1efa Qz1f2e Qz1f1e Qz10d5 Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1529 Qz1527 Qz1684 Qz184e Qz1a9 Qz8b1 Qz1466 Qzd52 Qz12bc Qz138f Qz133e Qz1321 Qz1300 Qz18 Qz1390 Qze1 Qz8c7 Qz81 Qz11c8 Qz138e Qze99 Qze97 Qz5 Qz670 Qzc08 Qz1e Qzc0d.
Import Qz1f30.
Open Scope N_scope.

Definition cache_locations (pl bs msg:word 64) item :=
forall c k,instance_segments item c k -> (w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c.

Definition cache_crossing {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item :=
exists prior L r b len c k,
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior /\
registered_storage_table prior(table_address r) /\lo<=w2n(table_address r) /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
List.In r L /\instance_segments r b len /\instance_segments item c k /\
w2n msg+176<=w2n c /\lo<w2n c+k /\~segment_apart b len c k.

Lemma sload_registered_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item :
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence -> cache_locations pl bs msg item ->
~cache_crossing s bs pl rows n bo arr tx log buf address msg fence first lo item ->
exists L, floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
storage_cache_gap bs pl bo tx log msg fence L item.
Proof.
intros Live PL BL LT LB BF Loc No.
destruct(registered_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Live)as(L & Rows & Registered).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _).
exists L;split;[exact Rows|].
intros b len c k Own Seg. pose proof(Loc c k Seg)as Where.
destruct Own as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]]]]];try solve[unfold segment_apart;lia].
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))as((Base & Width & Wide & Rep) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)as(Min & Positive & End).
assert(Early:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early S). unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Where as[EarlyCache|Late];[unfold segment_apart;lia|].
destruct(Registered r I)as(Low & prior & Prev & Reg).
assert(H:w2n(table_address r)<=w2n b).
{ destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & ((Rn & Ro & _) & Rk & _) & _).
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
destruct(classic(segment_apart b len c k))as[Yes|Bad];[exact Yes|].
exfalso;apply No;exists prior,L,r,b,len,c,k.
refine(conj Prev(conj Reg(conj Low(conj Rows(conj I(conj S(conj Seg(conj Late(conj _ Bad))))))))).
unfold segment_apart in Bad;lia.
Qed.

Lemma cache_prefix_initial {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->
witness_cache_after_workspaces start ws ->
(forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall kb,FLOOKUP(globals s)evm_key_name=Some(ValWord kb) -> cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys (hp & old & fresh & warm & Layout) kb At.
specialize(Keys kb At).
pose proof Layout as(H & A & Cap & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
assert(Span:forall b len,cache_regions ws item b len ->w2n ws<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> & _)|S];[lia|].
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(instance_segment_after_header s bs item Ready b len S);lia.
- exact(proj2(proj2(cache_regions_fit s bs ws item Low Cache b len Seg))). }
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(cache_regions_frame s s bs hp ws item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- split.
+ intros b len S;destruct(Span b len S);pose proof(block_key_above_record bs ltac:(lia));left;lia.
+ split.
* intros b len S;destruct(Span b len S);right;lia.
* exists hp,old,fresh,warm;split.
{ exact(runtime_lookup_layout_frame s s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A (conj(N.le_refl _)Cap) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base & Width & Stride & Rep) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride c k T)as(B & Min & End).
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.


Lemma initial_cache_locations {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo ws item :
witness_storage_cache s bs ws item ->sourceBase<=w2n ws ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->
cache_locations pl bs msg item /\~cache_crossing s bs pl rows n bo arr tx log buf address msg fence first lo item.
Proof.
intros Cache Low PW BM.
assert(R:forall b len,instance_segments item b len -> w2n pl+64<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg.
pose proof(cache_regions_fit s bs ws item Low Cache b len(or_intror Seg))as(_ & _ & End).
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(instance_segment_after_header s bs item Ready b len Seg);lia. }
split;[intros b len S;left;exact(R b len S)|].
intros(_ & _ & _ & _ & _ & c & k & _ & _ & _ & _ & _ & _ & Seg & Late & _).
specialize(R c k Seg);lia.
Qed.







Local Opaque evaluate guest_table guestAst.
End Qz1f31.

Module Qz1f32.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc3e Qzc3d Qzc1d Qzc1c Qz930 Qzc1b Qz3ab Qz159 Qz4a.

Import Qzc3f Qz378 Qz973 Qzbd1.
Open Scope N_scope.


(* Pick a finite graph below the block record. The protected assertion
   quantifies over heap extensions, so instantiate it at its lower bound. *)
Definition forest_graph {F}(s:state 64 F) ws bs lo hi bound kinds live child :=
memory s(ws+n2w 24)%w=panSem.Word child /\
N.max(w2n ws+40)(w2n bound)<=w2n (bs:word 64) /\
witness_forest s bound lo hi kinds live /\
witness_range_separated 0 (w2n ws+40)kinds live /\
live_child live child /\hi<=w2n ws.




Definition forest_cells (ws:word 64) lo hi kinds live : footprint :=
fun a=>a=(ws+n2w 24)%w \/cells(trie_graph_assertion kinds live)a \/cells(witness_value_slices lo hi kinds live)a.

Lemma forest_graph_frame {F}(s t:state 64 F) ws bs lo hi bound kinds live child:
forest_graph s ws bs lo hi bound kinds live child ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
allocated_through(w2n bs)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->
(forall a,forest_cells ws lo hi kinds live a ->memory t a=memory s a) ->
block_witness_forest t ws bs lo hi.
Proof.
intros(Root & Fit & (Blocks & Graph & Values) & Sep & In & End) B Alloc W Keep.
refine(protect_block_witness_forest t ws bs bound kinds live child lo hi B Alloc W _ Fit _ Sep In End).
- rewrite Keep;[exact Root|now left].
- split;[exact Blocks|split].
+ apply(holds_local _ (memory s) (memory t));[intros a C;apply Keep;right;left;exact C|exact Graph].
+ apply(holds_local _ (memory s) (memory t));[intros a C;apply Keep;right;right;exact C|exact Values].
Qed.

Import Qzaff Qz425 Qz440.
Lemma forest_cell_span {F}(s:state 64 F) ws bs lo hi bound kinds live child a:
forest_graph s ws bs lo hi bound kinds live child ->
forest_cells ws lo hi kinds live a ->
w2n a=w2n ws+24 \/ (w2n ws+40<=w2n a /\w2n a+8<=w2n bound).
Proof.
intros(_ & Fit & ((Layout & _) & _) & Sep & _) Cell.
pose proof(w2n_lt bs)as Max.
assert(Lower:forall node,live node ->w2n ws+40<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[trie_block_bytes]in Bad;lia. }
destruct Cell as[->|Fields];[left;apply frame_slot_offset;lia|right].
destruct Fields as[(node & In & [->|Edge])|(node & off & In & At & Either)].
- specialize(Layout node In);specialize(Lower node In);destruct(kinds node);cbn[trie_block_bytes]in Layout;lia.
- specialize(Layout node In);specialize(Lower node In).
destruct(kinds node);cbn[trie_block_bytes]in Layout;try contradiction.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ destruct Edge as(i & Small & ->);unfold slot_address;rewrite frame_slot_offset by lia;lia.
- specialize(Layout node In);specialize(Lower node In).
assert(B:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node);cbn[trie_value_offset]in At;try discriminate At;
injection At as <-;cbn[trie_block_bytes];lia. }
destruct Either as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1f32.

Module Qz1f33.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qzd4 Qz184.
Import Qz6a5 Qz884 Qz6a4 Qz173 Qz6a2 Qz17c Qz1d0 Qz41a Qz1c6.
Definition world_cache_row:record_table:={|record_offset:=32;record_key_size:=32;record_stride:=32;record_half:=32|}.
Definition allocate_block := Seq(allocate_global_bytes(strlit "bs")80)block_state_fields.
Definition install_world_cache:=DecCall(strlit "t")One(strlit "htab_new")(constructor_operands 32 32)
(Seq(install_field(strlit "ws")world_cache_row) allocate_block).
Example world_cache_initializer:world_state_fields=Seq(Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))install_world_cache.
Proof. reflexivity. Qed.

Theorem returned_world_cache {F}(s t:state 64 F) ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(install_world_cache,s)=(Some(panSem.Return ret),t) ->
exists block final base,mapped block /\stored_record_table block ws tab base world_cache_row /\
heap_ptr_at block base /\aligned 3 base /\w2n base<=w2n heap_limit /\
evaluate(allocate_block,block)=(Some(panSem.Return ret),final) /\state_frame t=state_frame final.
Proof.
intros M H Al Low Hi Ws Old Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & Args & Look & New & Body & ->).
cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(returned_record_constructor entry mid tab 32 32 32 v M H Low Hi Al ltac:(vm_compute;reflexivity) eq_refl eq_refl New)as(-> & base & Created).
lazymatch type of Body with evaluate(_,?en)=_=>set(st:=en)in * end.
destruct(returning_sequence (install_field(strlit "ws")world_cache_row) allocate_block st last ret eq_refl Body)as(block & Store & Rest).
assert(Name:FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws));rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (function_body guestFn_htab_new,entry)(proj1 M) eq_refl _ _ New);exact Ws. }
destruct(table_field_store st block ws (strlit "ws") tab base 40 world_cache_row Name (bind_same _ _ _) ltac:(reflexivity) Old Created Store)as(Layout & Gl & _).
exists block,last,base;split;[exact(mapped_preserved _ st _ _ Store (mapped_preserved _ entry _ _ New M))|];split;[exact Layout|split;[unfold heap_ptr_at;rewrite Gl;exact(proj1 Created)|]].
split;[exact(proj1(proj2 Created))|split;[exact(proj2(proj1(proj2(proj2 Created))))|auto]].
Qed.

Import Qz8ec.
Theorem world_cache_at_block_return {F}(s t:state 64 F) ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(install_world_cache,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) /\stored_record_table t ws tab bs world_cache_row.
Proof.
intros M H Al Low Hi W Old Run.
destruct(returned_world_cache s t ws tab ret M H Al Low Hi W Old Run)as(block & final & bs & Mb & ((D & Slot) & Gap & Empty) & Ptr & A & Cap & Rest & Exit).
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80)block_state_fields block final ret eq_refl Rest)as(b & Alloc & Fields).
destruct(allocate_global_layout block b _ 80 bs (proj1 Mb) Ptr Cap eq_refl Alloc)as(_ & _ & _ & G).
assert(OldWords:forall a,w2n a+8<=w2n bs ->memory t a=memory block a).
{ intros a Range;change(memory(state_frame t)a=memory block a);rewrite Exit.
apply(allocate_field_tail (strlit "bs")80 block_state_fields ltac:(discriminate) eq_refl block_state_fields_preserve_input block final a ret Mb);[exists bs;auto|exact Rest]. }
exists bs;split.
- change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Exit;change(FLOOKUP(globals final)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,b)(proj1(mapped_preserved _ _ _ _ Alloc Mb)) initialized_block_key_frame _ _ Fields);change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs));rewrite G,FLOOKUP_UPDATE;reflexivity.
- split;[rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (install_world_cache,s)(proj1 M) eq_refl _ _ Run);exact W|].
assert(Dom:memaddrs t=memaddrs block).
{ change(memaddrs(state_frame t)=memaddrs block);rewrite Exit;exact(proj1(evaluate_invariants _ _ _ _ Rest)). }
split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite OldWords;[exact Slot|change(w2n(ws+n2w 32)%w+8<=w2n bs);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
split;[exact Gap|apply(empty_header_transport block t bs bs tab _ _ _ Empty (N.le_refl _) Dom)].
intros off Fit;unfold gas_cell;apply OldWords;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qz1f33.

Module Qz1f34.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.

Import panLang.
Import Qz76 Qz1c6 Qz1f32 Qz3 Qz17c Qz1 Qz51 Qz6a3 Qz18 Qzbe4 Qz888 Qz3ab Qzc1c Qz88e Qz889 Qzc1f Qz159 Qz63 Qz4f Qzc3c Qz1f33 Qzc40 Qzc1e.
Open Scope N_scope.
Local Opaque evaluate.

Definition cache_bounded_forest {F}(s:state 64 F) ws bs lo hi :=
exists tab bound kinds live child,
memory s(ws+n2w 32)%w=panSem.Word tab /\w2n tab+88<=w2n bs /\
w2n bound<=w2n tab /\forest_graph s ws bs lo hi bound kinds live child.

Theorem state_init_places_forest_before_cache {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:
mapped s ->arena_pointers s ws fp sp ->ordered_arenas ws fp sp ->
owned_witness_database s db descriptors n lo hi ->
w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\cache_bounded_forest t ws bs lo hi.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(state_init_witness_entry s t ws db hash descriptors n lo hi ret
M (proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)
as(en & decoded & value & post & closed & _ & DB & H & Owned & Decode & Map & Frame &
Room & Ws & DbCell & LocalRoot & MapPost & Mem & G & Finish & FinalMem & FinalG).
set(base:=heap_next ws(n2w 40))in *.
destruct(Frame fp sp Arena Order)as(Old & Ord).
destruct(decoded_witness_root_returns_forest en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia) ltac:(lia) DB H Decode)
as(bound & kinds & live & root & -> & Alloc & Forest & Sep & In).
assert(W:allocated_through(w2n ws+40)(globals post)).
{ rewrite G.
destruct(public_decoder_heap_floor en decoded base fp sp _ Map Old Ord Decode)as(top & Ptr & Grow & Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:allocated_through(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:has_word post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed & Check).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:witness_forest post bound lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(world_fields_install_witness_forest post closed bound ws root (w2n base) lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored & FinalForest & Keeps).
assert(Floor:allocated_through(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h & Heap & WH & Limit);destruct A as(h' & OldHeap & Bound & _).
rewrite Heap in OldHeap;injection OldHeap as <-.
exists h;split;[exact Heap|lia]. }
destruct(world_fields_back_allocation_before_block post closed _ ret MapPost Floor Finish)
as(bs & Bs & Older & Backed).
destruct(arena_check_sound _ block_setup_env_sound (function_body guestFn_decode_witness_to_mpt) eq_refl en decoded _ Map
(ex_intro _ _ (ex_intro _ fp(ex_intro _ sp(conj Old Ord)))) Decode Logic.I)
as(tab & f & p & AP & O).
destruct O as(TabLow & TabMax & _ & _ & _ & Al & _).
destruct Floor as(front & HTab & Fit & _);rewrite G,(proj1 AP)in HTab;injection HTab as <-.
rewrite world_cache_initializer in Finish.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
install_world_cache post closed ret eq_refl Finish)as(store & First & Rest).
destruct(store_keeps_bindings _ _ _ _ First)as(_ & Gl).
destruct(world_cache_at_block_return store closed ws tab ret (mapped_preserved _ _ _ _ First MapPost)
ltac:(unfold heap_ptr_at;rewrite Gl,G;exact(proj1 AP)) Al TabLow TabMax ltac:(rewrite Gl;exact Where) ltac:(lia) Rest)
as(block & B & _ & (_ & Slot) & Gap & _).
rewrite Bs in B;injection B as <-.
exists bs;split;[rewrite FinalG;exact Bs|].
exists tab,bound,kinds,live,root.
split;[rewrite FinalMem;exact Slot|split;[exact Gap|split;[lia|]]].
split;[rewrite FinalMem;exact Stored|split;[exact Older|split]].
- unfold witness_forest;rewrite FinalMem;exact FinalForest.
- split;[|exact(conj In Cap)].
intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
Qed.
End Qz1f34.

Module Qz1f35.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1f34 Qz1c5 Qz1c4 Qz3 Qz1 Qz7 Qz18 Qzbe4 Qz88f Qz5 Qz159 Qz8f Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.

Theorem setup_cache_bound {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->hi<=w2n hp ->
w2n descriptors+16*n<=w2n hp ->has_word s(strlit "nodedb")db ->
owned_witness_database s db descriptors n lo hi ->
evaluate(discard "state_init"state_setup_args,s)=(None,t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\cache_bounded_forest t hp bs lo hi.
Proof.
intros M (base & fp & sp & Arena & Ord) Hp Top Hi Descs Db Owner Run.
assert(base=hp) by (pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
pose proof Args as ActualArgs.
cbn [state_setup_args extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval s(header_load(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ H)as(hash & ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(state_init_places_forest_before_cache entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call).
Qed.
End Qz1f35.

Module Qz1f36.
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

Import Qz1f34 Qz1f35 Qzc3f Qzd4 Qz1 Qz882 Qz881 Qz150 Qz4a Qz876 Qz7 Qz18 Qzbfb Qz883 Qz81 Qz88f Qzbfa Qz5 Qzbf7 Qzbf4 Qzc42 Qz87a Qz159 Qzbd3 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma witness_workspace_frontier {F}(s:state 64 F) low st pad out:
database_workspace s low st pad out ->
exists hp,heap_ptr_at s hp /\sourceBase<=w2n hp<=w2n heap_limit /\low<=w2n hp /\w2n hp mod 8=0.
Proof.
intros((hp & fp & sp & (Hp & _) & Base & _ & _ & _ & _ & Al & _) & (q & Q & Floor & Top) & _).
rewrite Hp in Q;injection Q as <-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj (conj Base Top)(conj Floor Al))).
Qed.

Theorem setup_places_cache_after_forest {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 40=panSem.Word descriptors ->gas_cell s si 48=panSem.Word(n2w n) ->
gas_cell s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->
bounded_witness_rows s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->
aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists finish ws bs,reached after_state_setup finish p u /\code finish=guest_table /\
FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\cache_bounded_forest finish ws bs lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab & Tab & TabRange & High & Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG & PadG & OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u (strlit "nodedb")40 _ p (proj1 M)Marker At)
as(pc & ls & rt & val & t & Entry & Run & R1).
destruct(returned_registered_database_call s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia) Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia) Entry Run)as(-> & Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out(strlit "nodedb")
pc ls rt (ValWord tab) M W Si N SmallN As Ap St Pad Out Entry Run)
as(Mb & Wb & Frame & Locals).
assert(Sib:has_word b(strlit "si")si)by(unfold has_word;rewrite Locals by discriminate;exact Si).
assert(Count:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Frame;[exact Code| |];rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase & Base & CodeRange & CodeHigh & CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB & PadB & OutB).
destruct(setup_database_binding b u (strlit "codedb")56 _ p (proj1 Mb)Marker R1)
as(pc2 & ls2 & rt2 & codevalue & t2 & Entry2 & Run2 & R2).
pose proof(code_database_retains_witness_owner b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v) in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Run2 Mb).
pose proof(database_workspace_return b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")
Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp & Hp & HpRange & HpHigh & _).
assert(DbZ:has_word z(strlit "nodedb")tab).
{ apply bind_other;[discriminate|].
unfold has_word;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply bind_same. }
rewrite state_setup_shape in R2.
destruct(setup_suffix (discard "state_init"state_setup_args) after_state_setup z p u
eq_refl (proj1 Mz) eq_refl R2 Marker)as(finish & Init & Rest).
destruct(setup_cache_bound z finish hp tab descriptors n lo hi Mz (proj1 Wz) Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs & Bs & Bound).
destruct(returning_setup_witness_decoder z finish hp tab descriptors n lo hi Mz (proj1 Wz) Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en & last & hash & root & _ & _ & _ & _ & _ & _ & block & Forest & _).
destruct(block_witness_forest_at_state finish hp block lo hi Forest)as(_ & _ & _ & _ & Ws & _).
exists finish,hp,bs;exact(conj Rest(conj(proj1(mapped_preserved _ _ _ _ Init Mz))(conj Bs(conj Ws Bound)))).
Qed.
End Qz1f36.

Module Qz1f37.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz1f34 Qz1f36 Qzd4 Qz881 Qzbc6 Qz44f Qz4a Qz23 Qz6ad Qz876 Qz44a Qzbe6 Qz18 Qz81 Qz5 Qzbf6 Qzbec Qzbed Qzbf8 Qz11ca Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Theorem initialized_cache_placement input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
exists ws bs lo hi,88<=lo /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\cache_bounded_forest u ws bs lo hi.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors_above_sponge input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_places_cache_after_forest db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(finish & ws & bs & Route & Code & Bs & Ws & Bound).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
exists ws,bs,lo,(w2n si);split;[|exact(conj Bs(conj Ws Bound))].
eapply N.le_trans;[|exact Lo];vm_compute;discriminate.
Qed.
End Qz1f37.

Module Qz1f38.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qz1f34 Qz1f32 Qz1f37 Qz2e9 Qz23 Qz8ea Qz4fa Qz3b8 Qz18 Qz2ac Qzd3b Qz81 Qz55 Qzc1c Qz56 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Definition cache_placed {F}(s:state 64 F) ws bs :=
exists lo hi,88<=lo /\cache_bounded_forest s ws bs lo hi.

Theorem header_cache_placement input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->
forall ws bs,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) ->cache_placed h ws bs.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ (proj1 Ms) Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
intros ws bs W B;rewrite Gl in W,B.
destruct(initialized_cache_placement input ctxt s0 k st D Origin)as(w & b & lo & hi & Low & Name & Ptr & Bound).
rewrite W in Ptr;injection Ptr as <-;rewrite B in Name;injection Name as <-.
exists lo,hi;split;[exact Low|].
unfold cache_bounded_forest,forest_graph,Qzc1c.witness_forest in *;rewrite Mem;exact Bound.
Qed.
End Qz1f38.

Module Qz1f39.
Import Qz1ef8.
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
Import Qz1c5b Qzd65 Qz1ef9 Qz1c09 Qz1c13 Qz1822 Qz1efa Qz1f2e Qz1f1e Qz10d5 Qz8b7 Qzd4 Qz3 Qz17c Qz138d Qz1529 Qz1527 Qz1684 Qz184e Qz1a9 Qz8b1 Qz1466 Qzd52 Qz12bc Qz138f Qz133e Qz1321 Qz1300 Qz18 Qz1390 Qze1 Qz8c7 Qz81 Qz11c8 Qz138e Qze99 Qze97 Qz5 Qz670 Qzc08 Qz1e Qzc0d.
Import Qz1f30.
Import Qz159 Qz1f31 Qz1f38 Qz1f32 Qzc3f.
Open Scope N_scope.

(* Keep one concrete list of storage rows with its matching cache witness.
   Other witnesses of floored_live need not describe this same list. *)
Definition storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,witness_cache_after_workspaces start ws /\w2n pl+64<=w2n ws /\
cache_placed s ws bs /\cache_locations pl bs msg item /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L.

Definition storage_operand {F}(s:state 64 F)bs tx (pl:word 64) :=
forall ev,active_child s ev ->exists cm target,
w2n pl<=w2n cm /\w2n cm+40<=scratchStart /\
gas_cell s ev 112=Word cm /\gas_cell s cm 32=Word target /\
(w2n target+20<=w2n bs \/lookup_key s bs tx target).




Lemma storage_layout_seed {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ws item:
witness_storage_cache s bs ws item ->witness_cache_after_workspaces start ws ->
cache_placed s ws bs ->w2n pl+64<=w2n ws ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
runtime_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros C W Placed PW K Early Tables Live PL BL LT LB BF.
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & BT & TF & FM & _).
assert(S:sourceBase<=w2n ws)by(eapply N.le_trans;[|exact(proj1 W)];vm_compute;discriminate).
destruct(initial_cache_locations s bs pl rows n bo arr tx log buf address msg fence first lo ws item C S PW ltac:(lia))as(Loc & No).
destruct(sload_registered_gap s bs pl rows n bo arr tx log buf address msg fence first lo item Live PL BL LT LB BF Loc No)as(L & Rows & Gap).
exists ws,item,L;refine(conj W(conj PW(conj Placed(conj Loc(conj _(conj Gap Rows)))))).
refine(cache_prefix_initial start s bs pl rows n bo arr tx log _ msg fence first ws item C S W _ Tables kb K).
intros q E;change(FLOOKUP(globals s)evm_key_name=Some(ValWord q))in E;rewrite K in E;injection E as <-;lia.
Qed.
End Qz1f39.

Module Qz1f3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz184e Qz129f.
Import Qz181e Qz1f39 Qz8b7 Qz12bc Qz12ab Qz6a5 Qz129d.
Open Scope N_scope.

Definition remaining_links {F}(s:state 64 F) tx:Prop:=
linked_transaction_field s tx(Build_record_table 24 52 56 32) /\
linked_transaction_field s tx(Build_record_table 56 20 24 8).

Lemma row_transfer_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo L:
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L ->
lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
transaction_fields_after_record s tx ->remaining_links s tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(prior &
(rn & Count & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _ & _ & Hist & _) & _)
(Tables & Cache & Ix) Order (Storage & Created).
destruct Dir as(_ & (_ & Field) & _ & _ & Heap & _ & Log & _ & (Outer & _) & _).
split;[refine(conj Tables(conj Ix(conj Order _)))|exact Log].
destruct Cache as(hc & codeRow & Hc & (_ & Code) & LinkedCode & _).
destruct(proj1 Ix)as(ha & readRow & Ha & (_ & Read) & LinkedRead & _).
intros spec In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
1:exists ha,readRow;exact(conj Ha(conj Read LinkedRead)).
2:exact Storage.
2:exists hp,outer;exact(conj Heap(conj Field Outer)).
2:exists hc,codeRow;exact(conj Hc(conj Code LinkedCode)).
3:exact Created.
all:match goal with |-linked_transaction_field _ _ (Build_record_table ?off _ _ _)=>
destruct(Hist hp rn Heap Count off ltac:(cbn;auto))as(row & Cell & Live & _);
exists hp,row;exact(conj Heap(conj Cell Live)) end.
Qed.

Lemma head_transfer_rows {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
head_orders msg tx s ->remaining_links s tx ->
indexed_transfer_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Ix (_ & Order) Links.
exact(row_transfer_tables s bs pl rows n bo arr tx log buf address msg fence first lo L Rows Ix Order Links).
Qed.
End Qz1f3a.

Module Qz1f3b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1a8 Qz1b56 Qzd4 Qz3 Qz1 Qzde Qz8b1 Qze0 Qz18 Qz701 Qz3d2 Qz185 Qz5 Qz190 Qz149 Qzd3 Qzf73 Qz173 Qz30f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition operand_safe (ev a:word 64):Prop:=
a<>(ev+n2w 16)%w /\ (w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).

Lemma paid_binding_frame {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
binding_reaches s t key f args ->
active_child t ev /\forall a,operand_safe ev a ->memory t a=memory s a.
Proof.
intros Check M Fm Ev (vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as <-.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
set(en:=set_locals ls(dec_clock s)) in *.
destruct(gas_cell en ev 16) as[sp] eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run) as(G & _ & Other).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a (Diff & _);exact(Other a Diff).
- destruct(bool_decide(f=strlit "to_address_masked")) eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as <-|discriminate Check].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run) as(G & Mem).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a (_ & Out);apply Mem;lia.
Qed.

Fixpoint paid_chain (n:nat)(p:prog 64):option(prog 64):=
match n,p with
|O,_=>Some p
|S k,DecCall _ _ name _ q=>match operand_binding_price name with
|Some _=>paid_chain k q|None=>None end
|_,_=>None end.

Lemma paid_chain_frame {F} ev name tgt (u:state 64 F) n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path funds_mark tgt u p s ->
mapped s ->frame_record ev ->active_child s ev ->
(bound=true ->has_word s name(ev+n2w 240)%w) ->
exists z,caller_path funds_mark tgt u tail z /\mapped z /\active_child z ev /\
(forall a,operand_safe ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->has_word z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj (fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _ (DecCall ?key ?sh ?f ?args ?q) _=>
destruct(operand_binding_price f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:binding_reaches s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(paid_binding_frame s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(binding_tracks_to name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y (tracks_to name bound key f) Cut Next (mapped_preserved _ _ _ _ Run M) Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End Qz1f3b.

Module Qz1f3c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz4f5 Qz101e Qz1cd Qzd4 Qz3 Qz1 Qz1b58 Qzf6a Qz1c1b Qz1bec Qz40 Qz1011 Qz81 Qz54 Qz55 Qz5 Qz101f.
Open Scope N_scope.

Definition from_target:exp 64:=panLang.Load One (increment(strlit "msg")(n2w 32)).
Definition to_target:exp 64:=Var Local(strlit "to").

Lemma generic_address_actuals {F}(s:state 64 F) args vs p ls rt:
(List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target) ->
List.nth_error args 4=Some to_target ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists sender recipient,FLOOKUP ls(strlit "caller")=Some(ValWord sender) /\
FLOOKUP ls(strlit "to")=Some(ValWord recipient) /\
has_word s(strlit "to")recipient /\
(sender=recipient \/forall msg,has_word s(strlit "msg")msg ->gas_cell s msg 32=panSem.Word sender).
Proof.
intros Third Fourth Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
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
inversion tail15;subst. injection L as <- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qz101e.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & To).
split;[exact To|].
destruct Third as[At|At];destruct(Qz101e.mmap_nth _ _ _ _ _ Eval At)as(sv & [= <-] & From).
- right;intros msg M.
unfold from_target in From;cbn [eval] in From;rewrite(increment_eval _ _ _ _ M)in From.
cbn[ValWord mem_load mem_load_f]in From.
destruct(classical_dec _)in From;destruct(is_wf_shape _ _)in From;try discriminate From.
injection From as H;exact H.
- left;rewrite To in From;now injection From.
Qed.

Lemma binding_route_keys {F} k sh f args q (s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=leave_local s last k /\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|split;[reflexivity|]]].
intros key N;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma sat_bind_keys {F} root(start s t:state 64 F) k sh a q:
code s=guest_table ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->
exists en last,reached root start q en /\memory_globals en=memory_globals s /\code en=guest_table /\evaluate(q,en)=(None,last) /\t=leave_local s last k /\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
intros C R Run.
destruct(binding_route_keys _ _ _ _ _ _ _ Run)as(en & last & Child & Rq & -> & Slots).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:memory_globals en=memory_globals s /\code en=guest_table).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(reader_keep s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz & Gz).
split;[transitivity(memory_globals u);[reflexivity|unfold memory_globals;rewrite Mz,Gz;reflexivity]
|transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|exact(conj eq_refl Slots)]]]].
Qed.

Definition paid_addresses {F}(u en:state 64 F):Prop:=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
has_word u(strlit "to")recipient /\
(sender=recipient \/forall msg,has_word u(strlit "msg")msg ->gas_cell u msg 32=panSem.Word sender).

Definition pay_shape (pay:prog 64):Prop:=
pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")(dc_a(dc_q pay))(dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
dc_q(dc_q(dc_q(dc_q pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q pay))))).

Lemma paid_run {F} pay root(start u m:state 64 F):
(pay=cc_pay \/ pay=call_pay) ->code u=guest_table ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(function_body guestFn_generic_call)en /\memory_globals en=memory_globals u /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\state_frame m=state_frame mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\paid_addresses u en.
Proof.
intros Pay C R Run.
assert(Sh:pay_shape pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
rewrite E3 in R2,Run2;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & Slots3).
rewrite E4 in R3,Run3;destruct(sat_bind_keys _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & Slots4).
rewrite E5 in R4,Run4.
destruct(acall_none _ _ _ e4 l4 Run4)as(b & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & _ & Look & _);rewrite C4 in Look;apply generic_body_lookup in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(memory_globals e4=memory_globals u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(generic_address_actuals _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold has_word in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold gas_cell;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold has_word;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
rewrite !leave_local_key by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End Qz1f3c.

Module Qz1f3d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f3b Qz1f3c Qz1b56 Qzd4 Qz1b3c Qz3 Qz1 Qz19d2 Qz4a Qzde Qz8b1 Qz480 Qze0 Qz18 Qz872 Qz3d2 Qz5 Qz149 Qzd3 Qzf73.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.



Definition after_message op:=match operand_suffix op with Dec _ _ _ q=>q|p=>p end.
Definition after_target op:=match after_message op with Dec _ _ _ q=>q|p=>p end.

Lemma paid_scan op:(op=241 \/op=242) ->
paid_chain 8(function_body(opcode_decl op))=Some(operand_suffix op) /\
scanned_to(masked_operand_name op)8(function_body(opcode_decl op))false=true /\
operand_suffix op=Dec(strlit "msg")One(frame_slot 112)(after_message op) /\
spine_keeps(strlit "msg")funds_mark(after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma paid_targets:
spine_keeps(strlit "to")funds_mark(after_message 241)=true /\
after_message 242=Dec(strlit "to")One from_target(after_target 242) /\
spine_keeps(strlit "to")funds_mark(after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma message_safe ev:frame_record ev ->operand_safe ev(ev+n2w 112)%w.
Proof.
intros(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia.
- left;rewrite frame_slot_offset by lia;lia.
Qed.

Definition handler_addresses {F}(h u:state 64 F) ev:Prop:=
exists pm to,gas_cell h ev 112=panSem.Word pm /\has_word u(strlit "msg")pm /\
has_word u(strlit "to")to /\
(to=(ev+n2w 240)%w \/(operand_safe ev(pm+n2w 32)%w ->gas_cell h pm 32=panSem.Word to)).

Theorem funds_addresses {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body(opcode_decl op))h ->
handler_addresses h u ev.
Proof.
intros Op M Fr Ev Path.
destruct(paid_scan op Op)as(Cut & Scan & Sh & KeepMsg).
destruct(paid_chain_frame ev (masked_operand_name op)tgt u 8 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(gas_cell h ev 112)as[pm]eqn:Ptr.
assert(Cell:gas_cell z ev 112=panSem.Word pm)by(unfold gas_cell;rewrite Keep by exact(message_safe ev Fr);exact Ptr).
rewrite(frame_slot_read z ev 112 pm Ez (scalar_frame_access z ev 112 Mz Fr ltac:(lia) eq_refl) Cell)in Read.
injection Read as <-.
assert(Msg:has_word u(strlit "msg")pm)by(unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepMsg);apply lk_same).
destruct paid_targets as(KeepCall & Code & KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _ (or_introl eq_refl)))).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Rest eq_refl)as(rv & ReadTo & Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in *.
assert(Key:has_word x(strlit "msg")pm)by apply lk_same.
unfold from_target in ReadTo;cbn[eval]in ReadTo;rewrite(increment_eval _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as <-.
destruct(gas_cell z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _ (or_intror _)))).
+ unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Tail KeepCode),lk_same.
change(Some(Val(gas_cell z pm 32))=Some(ValWord to));now rewrite At.
+ intro Safe;unfold gas_cell in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End Qz1f3d.

Module Qz1f3e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e51 Qz1d56 Qzcca Qzce7 Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qz8f2 Qz6ac Qzd52 Qzd54 Qz450 Qz23 Qze97 Qz4f Qz3dc Qz1ed0 Qz12ab Qz1ebf Qzd4 Qz10d5 Qzdf7 Qz8f3.
Open Scope N_scope.
Local Opaque evaluate.

Example prologue_requires_initialization:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark ProofBatch0085.Qz1d56.before_journal_name prologue=false.
Proof. vm_compute;reflexivity. Qed.







Import Qz1ecd.
End Qz1f3e.

Module Qz1f3f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz10d5 Qzd54 Qzd4 Qz3 Qz17c Qz60f Qz1 Qz450 Qz150a Qzde Qze50 Qz32a Qz8b1 Qz23 Qz1ec7 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz18 Qz186f Qzdf7 Qz185e Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz18bd Qz3dc Qz12a1 Qz1ec8 Qz1ec9 Qze1 Qz31e Qz1d56 Qz81 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz14f9.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.

(* The scratch child supplies the transfer operands. The heap message still
   anchors the transaction's access tables throughout the nested call. *)
Definition nested_transfer_rows {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
gas_cell en msg 16=panSem.Word sender /\gas_cell en msg 32=panSem.Word recipient /\
separated_block_account_key bs sender /\separated_block_account_key bs recipient.

Theorem nested_transfer_frame input ctxt s0 k lower en r fin ev msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->nested_transfer_rows en msg ->
forall a,scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->transfer_call_frame en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first
& sender & recipient & Live & Journal & From & To & SR & RR)
a High Cursor.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:returning_witness_read_cell move m a).
{ intros u y rv Seen Exit;pose proof(reached_trans _ _ _ _ _ _ Move Seen)as Read.
exact(returning_prologue_witness_separate input ctxt s0 k en u y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Whole Exit)) Pro Read High Cursor Exit). }
exact(proj2(initialized_indexed_move_high input ctxt s0 k m t v lower a block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0) High Witness)).
Qed.
End Qz1f3f.

Module Qz1f40.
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
Import Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzc08.
Import Qz1684 Qz1466.
Import Qzdcb Qz150 Qz184 Qz1ba Qzd4.
(* A superset of the registry can contain unused addresses. Retain the
   terminal values and both kinds of storage references used by replay. *)
Definition storage_reference {F}(s:state 64 F)log address p:Prop:=
(exists nodes next i width,leaf_table_slot s address 40 nodes /\leaf_table_slot s address 64 next /\
leaf_table_slot s address 0 width /\0<w2n i<w2n next /\node_link s nodes i 24 (width*n2w 8)%w /\node_link s nodes i 8 p) \/
(exists count i,FLOOKUP(globals s)journal_key=Some(ValWord count) /\w2n i<w2n count /\
(gas_cell s(journal_slot log i)0=Word p \/
(gas_cell s(journal_slot log i)0=Word address /\gas_cell s(journal_slot log i)16<>Word(n2w 0) /\
gas_cell s(journal_slot log i)24=Word p))).

Lemma registry_cut (all:list table_instance)(P:word 64->Prop):
exists selected,forall r,List.In r selected <->List.In r all /\P(table_address r).
Proof.
induction all as[|a rest (xs & Spec)].
- exists [];cbn;tauto.
- destruct(classic(P(table_address a)))as[A|A].
+ exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+ exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] & J);tauto].
Qed.

Lemma trim_registry (rows:list table_instance)(P:word 64->Prop):
exists small,(forall r,List.In r small ->List.In r rows) /\
forall p,registered_storage_table small p <->registered_storage_table rows p /\P p.
Proof.
destruct(registry_cut rows P)as(xs & Spec).
exists xs;split;[intros r I;exact(proj1(proj1(Spec r)I))|].
intro p;split.
- intros(q & I & E & W);apply Spec in I as(J & K);split;[exists q;auto|now rewrite <-E].
- intros((q & I & E & W) & K);exists q;split;[apply Spec;split;[exact I|now rewrite E]|auto].
Qed.

Theorem prune_storage {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
exists small,rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small /\
forall p,registered_storage_table small p <->registered_storage_table prior p /\storage_reference s log address p.
Proof.
intros(rn & L & N & Cap & (hp & outer & registry & Eq & Low & A & Tx & Ret & Keys & Inner) & Hist & Rt & O & Ext & Cv).
destruct(trim_registry registry(storage_reference s log address))as(small & Sub & Spec).
assert(S:forall p,registered_storage_table small p <->registered_storage_table prior p /\storage_reference s log address p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _ (conj _ (conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj (fun _=>iff_refl _) (conj Low(conj A(conj _ (conj _ (conj Keys _)))))).
+ destruct Tx as(Ts & Slot & Base & Al & H & Max & J & C & (Tr & Bound & Good & Apart) & nodes & next & Ns & Nx & Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
* split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
* exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|left].
destruct Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & nxt & live & slots & (_ & _ & _ & _ & _ & Width & _) & _) & _).
rewrite <-A;exists nodes,next,i,(n2w(table_bytes outer));auto 9.
+ intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p & P & Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|right]].
exists rn,i;split;[exact N|split;[exact I|right;rewrite <-A;auto]].
+ intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t & k & v & T & K & V & Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|right;right].
apply S;split;[exact H|right;exists rn,i;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End Qz1f40.

Module Qz1f41.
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
Import Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzc08.
Import Qz1684 Qz1466.
Import Qzdcb Qz150 Qz184 Qz1ba Qzd4.
Import Qz1f40 Qzed2.
(* Keep just the pointers common to two independent replay witnesses.
   Every live reference is determined by the same memory and journal. *)
Theorem intersect_storage {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other:
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first other ->
exists small,rollback_live_p s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small /\
forall p,registered_storage_table small p <->registered_storage_table prior p /\registered_storage_table other p.
Proof.
intros(rn & L & N & Cap & (hp & outer & registry & Eq & Low & A & Tx & Ret & Keys & Inner) & Hist & Rt & O & Ext & Cv).
intros(rn2 & L2 & N2 & _ & (hp2 & outer2 & registry2 & Eq2 & _ & A2 & Tx2 & Ret2 & _) & Hist2 & _).
rewrite N in N2;injection N2 as <-.
destruct Tx2 as(_ & _ & _ & _ & _ & _ & _ & _ & (Tr2 & _) & nodes2 & next2 & Ns2 & Nx2 & Term2).
pose proof Tx as(_ & _ & _ & _ & _ & _ & _ & _ & (Tr1 & _) & _).
destruct (reusable_address_unique s hp hp2 outer outer2 (proj1 Tr1) (proj1 Tr2) ltac:(congruence)).
destruct(trim_registry registry(registered_storage_table other))as(small & Sub & Spec).
assert(S:forall p,registered_storage_table small p <->registered_storage_table prior p /\registered_storage_table other p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _ (conj _ (conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj (fun _=>iff_refl _) (conj Low(conj A(conj _ (conj _ (conj Keys _)))))).
+ destruct Tx as(Ts & Slot & Base & Al & H & Max & J & C & (Tr & Bound & Good & Apart) & nodes & next & Ns & Nx & Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
* split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
* exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|].
destruct Ns as[_ Ns],Ns2 as[_ Ns2],Nx as[_ Nx],Nx2 as[_ Nx2].
rewrite Ns in Ns2;injection Ns2 as <-.
rewrite Nx in Nx2;injection Nx2 as <-.
apply (proj1(Eq2 p));exact(Term2 i p I Tag Val).
+ intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p & P & Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|]].
destruct(Ret2 i I Target Nonzero)as(q & Q & Reg2).
rewrite P in Q;injection Q as <-;apply Eq2;exact Reg2.
+ intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t & k & v & T & K & V & Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|].
destruct(Hist2 i I)as(q & k2 & v2 & T2 & _ & _ & Known2).
rewrite T in T2;injection T2 as <-.
destruct Known2 as[J|[J|J]];[now left|right;now left|right;right;apply S;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End Qz1f41.

Module Qz1f42.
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
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.

Import Qz1327 Qz1328 Qz1317 Qz1c5.
Import Qz415 Qz132f Qz1330 Qz81 Qz40 Qza1 Qz713.
Import Qz1331 Qz12c1 Qz127b Qz1326 Qz131f Qz1329 Qz131d.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08 Qze67.
Import Qz1b69.
Import Qz1b6a Qz183c Qz181c Qz107e Qz181f Qz182c Qz8b7 Qzd62 Qz1765 Qz140e Qz129f Qz177b.
Definition beacon_return_floor {F}(s:state 64 F) ev (fence:word 64):=
gas_cell s ev 216=Word(n2w 0) \/w2n fence<=w2n(theWord(gas_cell s ev 144)).

Lemma beacon_retdata_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
beacon_return_floor s ev fence ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) /\
beacon_return_floor t ev fence.
Proof.
intros M Fr (Stack & Ix) Valid Run Floor;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _ & _ & FM & MF & FH & _).
assert(Sep:forall a,w2n a+8<=w2n fence ->forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n hp<=scratchStart)in Hi;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep).
split;[intros a Bound;apply Keep,Sep;lia|rewrite Gl;split;[reflexivity|split;[auto|left;exact(zero_result_capacity s t ev (proj1 M)Ev Len Run)]]].
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & Dst & _ & _ & Keep).
split;[intros a Bound;apply Keep;[left;lia|apply Sep;lia]|].
split;[now rewrite Keys,FLOOKUP_UPDATE|split;[intros [];now rewrite Keys,FLOOKUP_UPDATE|]].
right;rewrite Dst;change(w2n fence<=w2n hp);lia.
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2 & old2 & fresh2 & warm2 & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(Ptr2 & _ & Hi2 & _).
unfold heap_ptr_at in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia) Run W)as(_ & Keys & _ & Keep).
assert(Lower:w2n fence<=w2n dst).
{ destruct Floor as[Zero|Ord];[rewrite Capacity in Zero;injection Zero as ->;change(w2n len<=0)in Within;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia|rewrite Dst in Ord;exact Ord]. }
split;[intros a B;apply Keep;[left;lia|apply(Sep a B);cbn;auto]|].
split;[apply Keys|split;[intro;apply Keys|]].
right;unfold gas_cell;rewrite Keep.
* unfold gas_cell in Dst;rewrite Dst;exact Lower.
* right;change(w2n hp<=scratchStart)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate.
Qed.

Import Qzd65 Qz670.
Theorem beacon_retdata {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->G t /\beacon_return_floor t ev fence.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor (Inv & (Warm & Fields) & Old).
destruct(beacon_retdata_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)
as(Early & Accounts & Names & FT).
destruct(retdata_lookup_frame s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(_ & (hp & old & fresh & warm & Lay & LK)).
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(hs & top & Hs & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1 Lay)as(H & _ & _ & _ & Tx & _ & MF & _).
assert(hs=hp)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split;[|exact FT].
split.
- exact(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv (proj1 Lay) Hst Al Span BG TG Accounts Names D B Early LK).
- pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <- (Old a E);apply Early.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[L _]];try rewrite frame_slot_offset by lia;lia.
Qed.


Import Qz1577 Qz48c Qz494 Qz477 Qz131b Qz2b4 Qz1576.
Theorem beacon_message_result {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(beacon_retdata head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU & _).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
apply(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t Mu D B);[| |exact Low|exact GU].
- intros k In;apply Keys;apply in_or_app;now right.
- exact(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 8)(message_result_push p)
ltac:(destruct Q as[->| ->];vm_compute;reflexivity) u t _ (proj1 Mu)Push).
Qed.
End Qz1f42.

Module Qz1f43.
Import Qzd65.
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
Import Qz3 Qz5 Qz1 Qz8c Qzd2 Qzd4 Qz50 Qz8f Qzde Qz8b1 Qz173 Qz1c Qz18 Qzc Qz10 Qz414 Qz9d Qz156 Qz1d0 Qz17c Qz2b5 Qz167 Qz2b Qz42 Qz7 Qz51.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz4d Qz131c Qz712 Qz155 Qz8c Qz2b Qz67 Qz149 Qz166.
Import Qz4a Qz131d Qzc3 Qz4f Qz159.
Import Qzf0 Qz131e Qz492 Qz18d Qzddd.
Import alignment.
Import Qz1320 Qz1305 Qz12fe Qz12bc Qze97 Qze6f Qz1303 Qze93 Qz3d2.

Import Qz1327 Qz1328 Qz1317 Qz1c5.
Import Qz415 Qz132f Qz1330 Qz81 Qz40 Qza1 Qz713.
Import Qz1331 Qz12c1 Qz127b Qz1326 Qz131f Qz1329 Qz131d.
Import Qz1323 Qz1321 Qz414 Qz378 Qzc08 Qze67.
Import Qz1b69.
Import Qz1b6a Qz183c Qz181c Qz107e Qz181f Qz182c Qz8b7 Qzd62 Qz1765 Qz140e Qz129f Qz177b.

Import Qz133e Qz1347 Qz1f42 Qz182b Qz48c Qz494 Qz477 Qzef6 Qzf0c Qz1333 Qz131b Qz2b4 Qzebc.
Theorem beacon_failed_arm {F}(head s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_return_floor u parent fence ->G u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor (Inv & Ord) Run Flow.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:beacon_return_floor c parent fence).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold beacon_return_floor;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(beacon_rollback_call head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop) bound x y
M Name (fun _ _ W=>or_introl W) Inv Ord Ru (child_message_links_frame s u child msg Mem Links) Fc Roll)
as(Ta & Oa & _).
pose proof(beacon_failed_accounting head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
exact(beacon_message_result head c t failed_message_result parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(or_introl eq_refl) Mc Fr Ic Vc Pl Bo FC GC End Flow).
Qed.
End Qz1f43.

Module Qz1f44.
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
Import Qz5 Qz1 Qzde Qz18 Qz81 Qz4a Qz8b1 Qz378 Qz17a Qz48c Qzf0c Qz133e Qz1305 Qz127b Qz2b5 Qz2b4 Qz1314 Qz2c8 Qz17b Qz1f43 Qz182c Qz1596 Qz1576 Qz107e Qz8b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_failed_suspended {F}(head s u t:state 64 F) child parent previous rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Run Flow.
pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(beacon_failed_arm head s u t child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf (suspended_output_valid u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)
View Pl Bo (or_introl(proj1 Su)) Gu Run Flow).
Qed.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)(builder_index_name true::catalog_opcode_keys)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma beacon_copy(s t:state 64 F) hi:
mapped s ->hi+32<dimword 64 ->selected_output_range s scratchStart hi ->
evaluate(cleanup_copy,s)=(None,t) ->G s ->G t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart hi(proj1 M) End Range Run)as K.
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
eapply beacon_heap_transfer;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma beacon_release(s t:state 64 F) (ev:word 64) r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(cleanup_release,s)=(r,t) ->G s ->G t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

eapply beacon_heap_transfer;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply HK;lia|exact Gi].
Qed.
End Suffix.

Import Qz148 Qz48a Qz2b2 Qzf0 Qz492 Qz494 Qz489 Qz477 Qz17c Qz3e4 Qz2dd Qz8b1.
Import Qz1f42 Qz131b Qz1b6b Qz134d Qzd4.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma beacon_before_release root(start s t:state 64 F) kind r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(beacon_copy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t hi
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem beacon_message_dispatch root(start s t:state 64 F) kind ev r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record ev ->active_child s ev ->hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>beacon_before_release root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u ev).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(beacon_release head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t ev _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.



(* On a suspended CALL, the parent's old return capacity is zero.  Thus the
   first result cannot reuse an array from below the builder fence. *)
Theorem beacon_suspended_dispatch root(start s u t:state 64 F) kind child parent previous rec r hi:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->active_child u parent ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
has_word u(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch u ->
hi+32<dimword 64 ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->reached root start p u ->
evaluate(p,u)=(None,v) ->selected_output_range v scratchStart hi) ->
(forall c,reached root start incorporate_success_call u ->evaluate(incorporate_success_call,u)=(None,c) ->
Good c /\indexed_stack_state c parent previous bs pl rows n bo arr tx log builder msg fence first /\
parent_fields u c parent) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Merge Flow Run.
apply(beacon_message_dispatch root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- exact(beacon_failed_suspended head s u v child parent previous rec o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Arm OK).
- unfold returned_message_arm in Arm,Site.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Arm OK)as(c & Succ & End).
destruct(Merge c (reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) Succ)as(Gc & Ic & Fields).
injection View as Mem Dom Be.
assert(Zero:gas_cell c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold success_parent_fields;cbn;tauto).
unfold gas_cell;rewrite Mem;exact(proj1 SO). }
exact(beacon_message_result head c v cleanup_result parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(or_intror eq_refl) (mapped_preserved _ _ _ _ Succ M) Fr Ic (or_introl Zero) Pl Bo (or_introl Zero) Gc End OK).
Qed.
End Dispatch.
End Qz1f44.

Module Qz1f45.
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
Import Qz5 Qz3 Qz18 Qz6a5 Qz1 Qz4a Qzd4 Qz1305 Qz8b1 Qz1321 Qz378 Qzde Qz1323 Qz134b Qz134c Qz486 Qz2b2 Qz134d Qz135b Qz1353 Qz1350 Qz135a Qz2b5 Qz183c Qz107e Qz182c Qz8b7 Qz1765 Qz129f Qz177b Qz1b6b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
(* In addition to the indexed handles, protect the complete builder prefix
   when a successful child appends logs and merges the deletion set. *)
Definition beacon_success_cells bs tx msg items parent (fence:word 64):footprint:=
fun a=>parent_log_cells bs tx msg items parent a \/w2n a+8<=w2n fence.

Local Example success_builder_keys:forallb(fun k=>call_global_check k(preserves_key k 12)incorporate_success_call)
[strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem beacon_success_merge {F}(head s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log s parent P /\repayment_union_sites s P) ->
evaluate(incorporate_success_call,s)=(None,t) ->
G t /\indexed_stack_state t parent previous bs pl rows n bo arr tx log builder msg fence first /\parent_fields s t parent.
Proof.
intros builder G M Fr Gap Ch (Stack & Handles) Pl Bo (Inv & (Warm & Fields0) & Old) Sites E.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(success_heap_growth s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(success_layout_away s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B|B];[exact(parent_log_band s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(success_call_owned_log_frame s t parent child hp R M Fr Gap (proj1 Stack) Ch Ptr Limit Band (or_introl(or_intror eq_refl)) Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,success_layout_cells bs tx msg ((old++fresh)++warm) parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i success_parent_fields ->gas_cell t parent i=gas_cell s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>success_layout_key s t None key I (proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).

assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
assert(KB:forall k,List.In k [strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 12) _ ((proj1(forallb_forall _ _))success_builder_keys _ I) s t _ (proj1 M) E). }
assert(New:indexed_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ apply(indexed_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P A Span);try assumption;apply Keys;cbn;auto. }
split.
- split.
+ eapply(beacon_lookup_transfer s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top old fresh warm M Inv Layout P A Span);
try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|apply KB;now left|intro b;apply KB;destruct b;cbn;auto].
+ pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
* split.
-- apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
-- apply(transaction_field_floor_frame s t tx Fields0);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
* intros a D;rewrite <- (Old a D);apply Early.
destruct D as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
- split;[split;[|exact(proj2 New)]|exact Fields].
destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & stackTop & Facts).
split;[unfold active_child;rewrite(Keys (strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys (strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys (strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,stackTop;rewrite (Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys (strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys (strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
Qed.

Import Qz1f44 Qz48c Qz81 Qz133e Qzf0c Qz127b Qz1596 Qz378 Qz148 Qz1314 Qz494 Qz477.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem beacon_owned_dispatch root(start s u t:state 64 F) kind child parent previous rec r hi:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->active_child u parent ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
has_word u(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch u ->
hi+32<dimword 64 ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->reached root start p u ->
evaluate(p,u)=(None,v) ->selected_output_range v scratchStart hi) ->

w2n child+280<=w2n parent ->
(forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run.
exact(beacon_suspended_dispatch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
root start s u t kind child parent previous rec r hi Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View
Pl Bo Gu K NC At High Range
(fun c _ Succ=>beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Succ) Flow Run).
Qed.
End Dispatch.
End Qz1f45.

Module Qz1f46.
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
Import Qz5 Qz18 Qz1 Qz4a Qzd4 Qz1305 Qz1321 Qzde Qz1323 Qz134d Qz1350 Qz135a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1896 Qz136b Qz136c Qz1b3e Qz136f Qz136a Qz1365 Qz135e Qz1364 Qz1366 Qz1279 Qz1363 Qz1362 Qz1321 Qz1c7.
Import Qz1f45 Qz6f5 Qz2ac Qz1981 Qz1377 Qz1273 Qz135f Qz1376.
Definition log_above {F}(u:state 64 F)parent(fence:word 64):=
forall l data,gas_cell u parent 88=panSem.Word l ->gas_cell u l 0=panSem.Word data ->w2n fence<=w2n data.

Theorem protected_success_sites {F}(u:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall Extra P:word 64 ->Prop,
(forall a,P a ->beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a \/Extra a) ->
(forall a,Extra a ->w2n a+8<=w2n hp) ->
(forall l data cap,gas_cell u parent 88=panSem.Word l ->gas_cell u l 0=panSem.Word data ->
gas_cell u l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
forall a,Extra a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
(forall b len,relocated_segment u parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a) ->
owned_merge_log u parent P /\repayment_union_sites u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L Extra P Sub BoundX LogX RelX.
pose proof(proj1 L)as(Ptr & _ & Limit & _ & _ & FM & MF & FH & _).
assert(High:w2n hp<=scratchStart)by exact Limit.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
split.
- destruct(Logs u eq_refl hp old fresh warm L)as(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & Apart).
pose proof(Floor l data Slot(proj1 Vec))as Bound.
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a Pa B;destruct(Sub a Pa)as[[A|A]|X];[exact(Apart a A B)| |].
2:{ specialize(BoundX a X);destruct B as[(i & J & ->)|Span].
- rewrite frame_slot_offset in BoundX by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- destruct(LogX l data cap Slot (proj1 Vec)(proj2(proj2 Vec)) ltac:(pose proof(w2n_lt l);lia)ltac:(lia)a X);lia. }
destruct B as[(i & J & ->)|Span];[rewrite frame_slot_offset in A by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia)|];lia.
- pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
destruct Pk as(tab & kk & nn & oo & cc & sz & st & Htab & _).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
set(Q:=fun a=>lookup_layout_cell bs tx msg((old++fresh)++warm)a \/(w2n a+8<=w2n fence \/Extra a)).
assert(Below:forall a,Q a ->w2n a+8<=w2n hp).
{ intros a [A|[A|A]];[exact(lookup_layout_below u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 L)a A)|lia|exact(BoundX a A)]. }
assert(Incl:forall a,P a ->Q a \/w2n parent<=w2n a).
{ intros a Pa;destruct(Sub a Pa)as[[[[Read|(i & J & ->)]| ->]|Early]|X];[left;now left| | |left;right;now left|left;right;now right];right.
- assert(i<=232)by(unfold success_parent_fields in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Arr:forall keys nodes ord cap size stride,deletion_ready u tab keys nodes ord cap size stride ->
forall ns,gas_cell u tab 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,Q a ->deletion_arrays_clear u tab stride a).
{ intros keys nodes ord cap size stride Ready ns N40 Heap a [A|A].
- exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride Ready ns N40 Heap a A).
- refine(heap_ready_clear u tab keys nodes ord cap size stride a Ready _ ns N40 Heap).
intros k o c K O Cap Small KO.
assert(Seg:relocated_segment u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact Htab|split;[exact K|split;[exact N40|split;[exact O|split;[exact Cap|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct A as[A|X];[|destruct(RelX _ _ Seg a X);[left|right];lia].
destruct C as(owns & Rt & Res);destruct(Res parent previous In _ _ Seg);left;lia. }
assert(D0:Qz136a.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A;exact(Arr keys nodes ord cap size stride R ns Ns Lo a(or_introl A)). }
intros en dst src At D S;right;left.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
assert(Fields:forall i,i<88 ->gas_cell en tab i=gas_cell u tab i).
{ destruct Order as(_ & _ & _ & _ & Top).
intros i Off;unfold gas_cell;rewrite Mem2;apply Keep;left;rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia);lia. }
apply(setters_from_preservation en tab _ _ Incl).
refine(deletion_setters_banded en tab keys nodes ord cap size stride parent Q(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+ intros a A;specialize(Below a A);lia.
+ refine(low_setter_from_arrays en tab keys nodes ord cap size stride Q(path_mapped _ _ _ _ Mu At)D Re _ _).
* intros a A;specialize(Below a A);exists stop;split;[exact Ptr'|lia].
* intros x Hit a A;specialize(Below a A).
refine(union_setter_arrays en x tab keys nodes ord cap size stride a(path_mapped _ _ _ _ Mu At)D Re _ _ Hit).
-- exists stop;split;[exact Ptr'|lia].
-- apply(initial_deletion_arrays en tab keys nodes ord cap size stride parent a Re Order);[lia|].
intros ns N LowNode ks nd os c K32 N40 O48 C80 SmallCap.
rewrite Fields in N,K32,N40,O48,C80 by lia.
exact(Arr keys nodes ord cap size stride R ns N LowNode a A ks nd os c K32 N40 O48 C80 SmallCap).
Qed.

Theorem beacon_success_sites {F}(u:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence in
owned_merge_log u parent P /\repayment_union_sites u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L P.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L (fun _=>False) P _ _ _ _).
- intros a A;now left.
- intros a [].
- intros l d c S D K Sm H a [].
- intros b len Seg a [].
Qed.
End Qz1f46.

Module Qz1f47.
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
Import Qz5 Qz4a Qzd4 Qzde Qz134d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1364.
Import Qz1981 Qz1376.
Import Qz1f46 Qzf0d Qzc08 Qzed2 Qzc0c Qz1044 Qz1353 Qze97.
Lemma equal_memory_rows {F}(s t:state 64 F)hp top base specs xs ys:
memory t=memory s ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row t base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s hp r) ->(forall r,List.In r ys ->reusable_instance_ready t top r) ->xs=ys.
Proof.
intros Mem X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
lazymatch goal with Other:represents_block_row t base spec ?peer|-_=>
assert(E:r=peer)by(
assert(A:table_address r=table_address peer)by(
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);unfold gas_cell in A,B;rewrite Mem in B;congruence);
rewrite <-(read_reusable_instance s hp r (Rx r (or_introl eq_refl))),
<-(read_reusable_instance t top peer (Ry peer (or_introl eq_refl))),A;
unfold read_table_instance,read_table_word,gas_cell;now rewrite Mem);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Definition reserved_log {F}(s:state 64 F)bs tx msg fence first parent:=
forall l data cap,gas_cell s parent 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->
w2n msg+176<=w2n data /\exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap).

Lemma reserved_log_facts {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent previous:
frame_record parent ->full_packet s parent previous ->w2n fence<=w2n msg ->w2n fence<=scratchStart ->
reserved_log s bs tx msg fence first parent ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first /\log_above s parent fence.
Proof.
intros Fr(tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & _) & _) FM FS Res.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Res l data cap Slot (proj1 Vec) (proj2(proj2 Vec)) Small).
split.
2:{ intros l' data' S D;rewrite Slot in S;injection S as <-;rewrite(proj1 Vec)in D;injection D as <-.
destruct(N.lt_ge_cases(w2n data)scratchStart);[destruct(Res ltac:(lia))|];lia. }
intros u Mem hp old fresh warm Lay.
exists l,data,count,cap;split;[unfold gas_cell;rewrite Mem;exact Slot|split;[unfold vector_words,gas_cell;rewrite Mem;exact Vec|]].
refine(conj Low(conj Top(conj Pos(conj Fit(conj Gap _))))).
pose proof(proj1 Lay)as(Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd).
assert(Lim:w2n hp<=scratchStart)by exact Hi.
intros a A D.
pose proof(parent_log_band u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent(proj1 Lay)Fr a A)as Band.
destruct D as[(i & J & ->)|Span].
- rewrite frame_slot_offset in Band by(cbn in J;pose proof(w2n_lt parent);intuition lia).
cbn in J;intuition lia.
- assert(Ha:w2n a+8<=w2n hp)by lia.
destruct(Res ltac:(lia))as(Above & owns & Rt & O).
destruct(reserved_lookup_apart s bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(equal_memory_rows u s hp h bs _ _ _ (eq_sym Mem) L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(equal_memory_rows u s hp h tx _ _ _ (eq_sym Mem) L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(equal_memory_rows u s hp h msg _ _ _ (eq_sym Mem) L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
pose proof Fr as(Pf & Roof & _).
destruct A as[[Read|(i & J & ->)]| ->].
+ specialize(Apart a Read);lia.
+ assert(i<=232)by(unfold success_parent_fields in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite frame_slot_offset in Ha by(pose proof(w2n_lt parent);change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite frame_slot_offset in Ha by(change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1f47.

Module Qz1f48.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz3.
Open Scope N_scope.
Import Qz159.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1ba Qzd52.
Import Qz1684.
Import Qz1321 Qzd65.
Import Qze97.
Import Qz184e Qze99 Qz156a Qz1386 Qz4f.
Theorem floored_merge_frame {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,lookup_layout_cell bs tx msg (L++(old++fresh)++warm) a \/w2n a+8<=w2n fence ->memory t a=memory s a) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Lay Pt Al Span After Dom Byt Keys Keep.
pose proof Lay as(_ & _ & _ & _ & TxF & _).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span
(Keys _ ltac:(do 4 right;now left))(Keys _ ltac:(do 3 right;now left)) Dom Byt).
intros a A;apply Keep;left;destruct A as[A|[A|[A|(r & b & len & I & Sg & C)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|auto]. }
refine(floored_cold_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Live Lay Layt(proj1 Span)After Dom Byt Keys _ _ _).
- intros a [A B];apply Keep;right;lia.
- intros a [A B];apply Keep;right;lia.
- intro Ext;destruct(Ext hp old fresh warm Lay)as(Gr & Ne);split.
2:{ intros r I b len a Sg C;apply Keep;left;right;right;right;exists r,b,len;split;[|auto].
apply in_app_or in I;apply in_or_app;destruct I;[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End Qz1f48.

Module Qz1f49.
Import Qz2ac.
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
Import Qz5 Qz3 Qz18 Qz1 Qz4a Qz8b1 Qz1321 Qz378 Qzde Qz134c Qz486 Qz2b2 Qz135b Qz1350 Qz135a Qz2b5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz184e Qz1f48 Qz1828 Qz54 Qz159 Qz1684 Qzd52 Qz81.
Definition merge_protected bs tx msg items (parent fence:word 64):footprint:=
fun a=>(lookup_layout_cell bs tx msg items a \/ w2n a+8<=w2n fence) \/a=(parent+n2w 88)%w.

Theorem floored_success_body {F}(caller s t:state 64 F) child parent rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:
let R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence in
mapped caller ->state_frame s=state_frame caller ->
reached incorporate_success_call caller(function_body guestFn_incorporate_child_on_success)s ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->has_word s(strlit "child")child ->
w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
owned_merge_log s parent R ->repayment_union_sites caller R ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros R M Same Visit Fr Gap Ev Ch After Live Lay Own Union E.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof Lay as(Ptr & Al & Limit & Bs & Tx & FM & MF & FH & _).
pose proof Live as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
assert(Low:forall a,lookup_layout_cell bs tx msg (L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->w2n a+8<=w2n hp).
{ intros a [[[A B]|[[A B]|[[A B]|(r & b & len & I & Sg & A & B)]]]|C];try lia.
pose proof(ready_segments_below s hp r b len(proj1(proj1 Gr r I))Sg);lia. }
pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [B| ->];[left;now apply Low|right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [B| ->].
2:{ split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
specialize(Low a B).
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
assert(Gl:globals s=globals caller)by exact(f_equal (@globals 64 F)Same).
assert(Evc:active_child caller parent)by(unfold active_child;now rewrite <-Gl).
assert(Pc:heap_ptr_at caller hp)by(unfold heap_ptr_at;now rewrite <-Gl).
pose proof(success_body_owned_log_frame caller s t parent child hp rv R M Visit Fr Gap Evc Ev Ch Pc Limit Band (or_intror eq_refl) Away Own Union E)as All.
destruct(checked_success_heap_growth (function_body guestFn_incorporate_child_on_success) s t hp _
ltac:(vm_compute;reflexivity) Ms Ptr Al Limit E Logic.I)as(top & Pt & At & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byt & _).
refine(floored_merge_frame s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp top old fresh warm L
Live Lay Pt At Span After Dom Byt _ (fun a B=>All a(or_introl B))).
intros k I;exact(full_globals_sound k _ (preserves_key_sound k 12)(function_body guestFn_incorporate_child_on_success)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 Ms) E).
Qed.
End Qz1f49.

Module Qz1f4a.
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
Import Qz5 Qz18 Qz1 Qzd4 Qz1305 Qz1321 Qzde Qz1323 Qz1350 Qz135a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1321.
Import Qz1981 Qz1377 Qz1376.
Import Qz1f46 Qz1f47 Qz184e Qz1f49 Qzc08 Qz670 Qz1828 Qz1044 Qz54 Qz159.
(* Separate only the heap allocations of the suspended packet. Its
   scratch records are already above every ready inner row. *)
Definition packet_allocations {F}(x:state 64 F)parent b len:=
relocated_segment x parent b len \/
exists l cap,gas_cell x parent 88=panSem.Word l /\gas_cell x l 0=panSem.Word b /\
gas_cell x l 16=panSem.Word(n2w cap) /\cap<dimword 64 /\w2n b<scratchStart /\len=8*cap.

Theorem packet_merge_sites {F}(x s:state 64 F) child parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
mapped x ->state_frame s=state_frame x ->
frame_record parent ->w2n child+280<=w2n parent ->has_word x(strlit "child")child ->
indexed_stack_state x parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain x bs tx msg fence first [(parent,previous)] ->full_packet x parent previous ->
reserved_log x bs tx msg fence first parent ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations x parent)r) ->
exists hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
let R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence in
owned_merge_log s parent R /\repayment_union_sites x R.
Proof.
intros M Same Fr Gap Ch I C Full Logs (prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _) Apart.
destruct(lookup_layout_exists x _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
assert(High:w2n hp<=scratchStart)by exact Limit.
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent previous Fr Full FM ltac:(lia) Logs)as(Own & Floor).
assert(Mem:memory s=memory x)by exact(f_equal (@memory 64 F)Same).
assert(Gl:globals s=globals x)by exact(f_equal (@globals 64 F)Same).
assert(New:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame x s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm (proj1 Lay)
_ Al (conj(N.le_refl _)Limit) _ _ (f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same) _).
- unfold heap_ptr_at;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem. }
exists hp,old,fresh,warm;split;[exact New|].
set(Extra:=fun a=>exists r b len,List.In r L /\instance_segments r b len /\contained_word b len a).
assert(Clear:forall b len,packet_allocations x parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
{ intros b len Seg a(r & c & k & J & Sg & A & B);destruct(Apart r J b len c k Seg Sg);lia. }
set(R:=merge_protected bs tx msg (L++(old++fresh)++warm)parent fence).
enough(Both:owned_merge_log x parent R /\repayment_union_sites x R).
{ split;[unfold owned_merge_log,vector_words,gas_cell;rewrite Mem;exact(proj1 Both)|exact(proj2 Both)]. }
refine(protected_success_sites x child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
C (or_introl eq_refl) Full M Fr Gap Ch I Own Floor hp old fresh warm Lay Extra R _ _ _ _).
- intros a [[B|B]|B];[|left;now right|left;left;now right].
destruct B as[B|[B|[B|(r & b & len & J & Sg & A)]]].
+ left;left;left;left;now left.
+ left;left;left;left;right;now left.
+ left;left;left;left;right;right;now left.
+ apply in_app_or in J as[J|J];[right;exists r,b,len;auto|].
left;left;left;left;right;right;right;exists r,b,len;auto.
- intros a(r & b & len & J & Sg & A & B).
pose proof(proj1(Ext hp old fresh warm New))as Gr.
pose proof(ready_segments_below s hp r b len(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Sg);lia.
- intros l d cap Slot D K Sm H;apply Clear;right;exists l,cap;auto 8.
- intros b len Seg;apply Clear;now left.
Qed.
End Qz1f4a.

Module Qz1f4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qzd4 Qz1f4a Qz4a Qzde Qz1376 Qz2c Qz136c Qz1981 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.

Import Qz8b1.

Definition log_capacity_ok {F}(s:state 64 F):Prop:=
forall ev,active_child s ev ->forall l data,gas_cell s ev 88=panSem.Word l ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 16<>panSem.Word(n2w 1).

Lemma capacity_headers {F}(a out:state 64 F) ev rec:
active_child a ev ->(forall e,active_child out e ->e=ev) ->
log_capacity_ok a ->frame_record ev ->full_packet a ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
log_capacity_ok out.
Proof.
intros Active Unique Big (Pf & Roof & _) Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros e E q b P D Z;rewrite(Unique e E)in P.
unfold gas_cell in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold gas_cell in Slot;rewrite Slot in P;injection P as <-.
assert(Header:forall i,List.In i [0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exact(Big ev Active v b Slot D Z).
Qed.
End Qz1f4b.

Module Qz1f4c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qz8f.

(* The canonical callee entry of a process_unchecked_system_transaction call at b: the entry state is
   determined by b (arguments evaluated at b, dec_clock b). *)
Definition system_call_entry {F}args(b en:state 64 F):=
exists vs body ls rt,extra.OPT_MMAP(eval b)args=Some vs /\lookup_code(code b)(strlit "process_unchecked_system_transaction")vs=Some(body,(ls,rt)) /\en=set_locals ls(dec_clock b).
Lemma system_call_entry_unique {F}args(b e1 e2:state 64 F):system_call_entry args b e1 ->system_call_entry args b e2 ->e1=e2.
Proof. intros(v1 & b1 & l1 & r1 & A1 & L1 & ->)(v2 & b2 & l2 & r2 & A2 & L2 & ->);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as <- <- <-;reflexivity. Qed.

Theorem direct_system_entry_canon {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\state_frame en=state_frame b /\system_call_entry args b en /\(en=sys \/after_system_return args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)]].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached (Seq call q) b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|]].
right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]].
Qed.

Import Qzcc1 Qz31b Qzcb8.
(* If sys is the canonical beacon callee entry, any first reached from the beacon site with the
   chains' exported relation is sys itself: the after-return case would reach sys with a smaller
   clock than first, which is at most clock b - 1 = clock sys. *)
End Qz1f4c.

Module Qz1f4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.

Import Qz1959 Qz1958 Qz127b.
Open Scope N_scope.

(* Parked frames' buffer fields against the chain of saved memory marks: for each adjacent child (c,rc) and parent (p,rp),
   the parent's buffer is placed and ends below the mark saved at rc+56, and that mark is below the bound of the frame above. *)
Fixpoint parked_buffers (m:Qz6ed.repair_memory)(upper:word 64)(fs:list(word 64*word 64)):bool:=
match fs with
|(c,rc)::rest=>
match rest with
|(p,rp)::_=>let mark:=load_table m rc 56 in
(scratchStart<=?w2n(load_table m p 24)) && (w2n(load_table m p 32)<=?w2n(load_table m p 40)) &&
(w2n(load_table m p 24)+w2n(load_table m p 40)<=?w2n mark) && (w2n mark<=?w2n upper) &&
parked_buffers m mark rest
|[]=>true
end
|[]=>true
end.

Lemma parked_buffers_mono m u u' fs:parked_buffers m u fs=true ->w2n u<=w2n u' ->parked_buffers m u' fs=true.
Proof.
destruct fs as[|(c,rc)rest];[auto|];cbn[parked_buffers].
destruct rest as[|(p,rp)rest'];[auto|].
rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A & B) & C) & D) & E)Le;repeat split;try assumption;lia.
Qed.

(* Footprint of the check: the saved marks and the parents' buffer fields. *)
Fixpoint parked_buffer_cells(fs:list(word 64*word 64))(a:word 64):Prop:=
match fs with
|(c,rc)::rest=>
match rest with
|(p,rp)::_=>a=(rc+n2w 56)%w \/a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells rest a
|[]=>False
end
|[]=>False
end.

Lemma parked_buffers_frame(m m':Qz6ed.repair_memory)u fs:
(forall a,parked_buffer_cells fs a ->m' a=m a) ->parked_buffers m u fs=true ->parked_buffers m' u fs=true.
Proof.
revert u;induction fs as[|(c,rc)rest IH];intros u Keep;[auto|].
destruct rest as[|(p,rp)rest'];[auto|].
cbn[parked_buffers].
unfold load_table in *;rewrite !Keep by(cbn;tauto).
rewrite !Bool.andb_true_iff;intros(H & Rest);split;[exact H|].
apply IH;[intros a A;apply Keep;cbn;tauto|exact Rest].
Qed.

(* Pop: the parent's buffer is placed against the restored mark, and the rest of the chain holds below it. *)
Lemma parked_buffers_pop m u c rc p rp rest:
parked_buffers m u((c,rc)::(p,rp)::rest)=true ->
let mark:=load_table m rc 56 in
scratchStart<=w2n(load_table m p 24) /\w2n(load_table m p 32)<=w2n(load_table m p 40) /\
w2n(load_table m p 24)+w2n(load_table m p 40)<=w2n mark /\w2n mark<=w2n u /\parked_buffers m mark((p,rp)::rest)=true.
Proof.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A & B) & C) & D) & E);auto.
Qed.

(* banked_launch_head with the parked buffer chain below the current frame_mem_ptr, at the same witnesses. *)
Definition banked_buffer_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack /\parked_banks(memory s)tail=true /\
placed_frame_buffer s ev /\
exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory s)fp((ev,rec)::tail)=true.

Lemma banked_buffer_launch {F}(start s:state 64 F):banked_buffer_head start s ->banked_launch_head start s.
Proof. intros(ev & rec & tail & root & stack & S & N & C & L & B & _);exists ev,rec,tail,root,stack;auto. Qed.

(* Pop projection at the finish_child entry: the parent's buffer is placed against the current frame_mem_ptr. *)
Lemma parked_parent_placed {F}(s:state 64 F)fp c rc p rp rest:
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->placed_frame_buffer s p.
Proof.
intros Fp Chk;destruct(parked_buffers_pop _ _ _ _ _ _ _ Chk)as(A & B & C & D & _).
exists fp;split;[exact Fp|split;[exact A|split;[exact B|lia]]].
Qed.

(* Pop projection after the release restores frame_mem_ptr to the child's saved mark. *)
Lemma parked_parent_restored {F}(s t:state 64 F)fp c rc p rp rest:
parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory s)rc 56)) ->
(forall a,a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells((p,rp)::rest)a ->memory t a=memory s a) ->
placed_frame_buffer t p /\
exists fp',FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\parked_buffers(memory t)fp'((p,rp)::rest)=true.
Proof.
intros Chk Fp Keep;destruct(parked_buffers_pop _ _ _ _ _ _ _ Chk)as(A & B & C & D & E).
assert(L:forall i,i=24 \/i=32 \/i=40 ->load_table(memory t)p i=load_table(memory s)p i).
{ intros i I;unfold load_table;rewrite Keep;[reflexivity|destruct I as[->|[->| ->]];tauto]. }
split.
- exists(load_table(memory s)rc 56);split;[exact Fp|];rewrite !L by tauto;split;[exact A|split;[exact B|exact C]].
- exists(load_table(memory s)rc 56);split;[exact Fp|].
apply(parked_buffers_frame(memory s)(memory t));[intros a Ca;apply Keep;tauto|exact E].
Qed.

(* Push: the new child's saved mark bounds the suspended parent's buffer and lies between the old and new frame pointers. *)



(* Pop premises of ContinuingJointParent.continuing_joint_parent at the iteration state, read off the parked buffer chain. *)



Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9.
Import Qz3d1 Qz18 Qz3cd Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qz50 Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63 Qz3ab Qz1270.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz6ba Qz1277 Qz6f5.
Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044 Qz159.
Import Qz136c Qz136e Qz136f.
Import Qz68.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz1374 Qz4b6 Qz3b9 Qz2ec Qz3d2.
Import Qz704 Qz466 Qz1b4.
Import Qz1375 Qz188f Qz1893 Qz188b.

Lemma parked_buffer_cells_shape fs a:parked_buffer_cells fs a ->
(exists c rc,List.In(c,rc)fs /\a=(rc+n2w 56)%w) \/(exists p r i,List.In(p,r)(List.tl fs) /\(i=24 \/i=32 \/i=40) /\a=(p+n2w i)%w).
Proof.
induction fs as[|(c,rc)rest IH];[intros[]|].
destruct rest as[|(p,r)rest'];[intros[]|].
intros[A|[A|[A|[A|More]]]].
- left;exists c,rc;split;[left;reflexivity|exact A].
- right;exists p,r,24;split;[left;reflexivity|split;[left;reflexivity|exact A]].
- right;exists p,r,32;split;[left;reflexivity|split;[right;left;reflexivity|exact A]].
- right;exists p,r,40;split;[left;reflexivity|split;[right;right;reflexivity|exact A]].
- destruct(IH More)as[(c' & rc' & I & E)|(p' & r' & i & I & Ii & E)];[left;exists c',rc';split;[right;exact I|exact E]|].
right;exists p',r',i;split;[|exact(conj Ii E)].
cbn[List.tl]in I|-*;destruct rest' as[|q rest''];[destruct I|right;exact I].
Qed.

(* Every cell of the parked buffer chain is an observed link of the active frame. *)
Lemma parked_buffer_cells_observed root stack ev rec tail a:
nested_frames root stack((ev,rec)::tail) ->parked_buffer_cells((ev,rec)::tail)a ->observed_link ev rec a.
Proof.
intros N C;destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Tail:forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r /\w2n r+104<=w2n p /\w2n p+280<=2965299200).
{ intros p r I;destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp).
pose proof Fp as(_ & Rp & _);change scratchEnd with 2965299200 in Rp.
assert(G:w2n r+104<=w2n p).
{ clear -N I;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E I.
induction N as[ev0 root0 Frame0 Gap0|root0 stack0 parent prev tail0 child rec0 Old IH Frame0 Below Gap0];intros ev rec tail E I;
injection E as E1 E2 E3;subst;[destruct I|].
destruct I as[Eq|In];[injection Eq as <- <-;destruct(nested_frame_geometry _ _ _ Old)as((_ & Pg & _) & _);exact Pg|exact(IH parent prev tail0 eq_refl In)]. }
lia. }
assert(Off:forall b i,w2n b+i<dimword 64 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i B;apply frame_slot_offset;exact B).
destruct(parked_buffer_cells_shape _ _ C)as[(c & rc & [E|I] & ->)|(p & r & i & I & Ii & ->)].
- injection E as <- <-;split;[left;exists 56;split;[lia|reflexivity]|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail c rc I)as(H1 & H2 & H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail p r I)as(H1 & H2 & H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia.
Qed.

(* Non-pop steps: observed cells kept and a larger frame pointer keep the parked buffer chain. *)
Lemma parked_buffers_observed {F}(s t:state 64 F)root stack ev rec tail u u':
nested_frames root stack((ev,rec)::tail) ->observed_equal s t ev rec ->w2n u<=w2n u' ->
parked_buffers(memory s)u((ev,rec)::tail)=true ->parked_buffers(memory t)u'((ev,rec)::tail)=true.
Proof.
intros N Obs Le Chk;apply(parked_buffers_mono _ u);[|exact Le].
apply(parked_buffers_frame(memory s));[|exact Chk].
intros a A;exact(Obs a(parked_buffer_cells_observed root stack ev rec tail a N A)).
Qed.
End Qz1f4d.

Module Qz1f4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qz46c Qz1b9.
Import Qz2b4 Qz46d Qzf0 Qze68 Qz477 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.

Import Qz4bf Qz4c4 Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qze4a.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.

Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.

Import Qz1e Qz3 Qz5 Qz18 Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz189a Qz5d5 Qz31e Qz63 Qz2e5.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b73 Qz1b07 Qz127b.
Import Qz1bb3 Qzf47 Qz31b.

Import Qz1f4d Qz1bb4 Qzf46.

Open Scope N_scope.

(* The combined live facts at a driver prefix state x: banked launch head with parked buffers, and the buffered frame at dec_clock x. *)
Definition bb_live {F}(start x:state 64 F):=banked_buffer_head start x /\active_buffered_frame(dec_clock x).

(* One prefix induction for both facts, with a single local step callback at the live iteration. *)
Theorem bb_prefix_induction {F}(start head:state 64 F) cut:
bb_live start(Qz2e5.initial_frames head) ->
(forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cut<=clock y ->
bb_live start x ->bb_live start y) ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->cut<=clock x ->bb_live start x.
Proof.
intros Seed Step x Past;induction Past as[|x y Past IH On Run];intros Active Time;[exact Seed|].
pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock x))with(clock x-1)in Cl.
exact(Step x y Past On Run Active Time(IH On ltac:(lia))).
Qed.

Lemma bb_banked {F}(start x:state 64 F):bb_live start x ->banked_launch_head start x.
Proof. intros(B & _);exact(banked_buffer_launch start x B). Qed.



Import Qz189e.
Import Qz1959 Qz1957 Qz188f.

(* Placed iterations keep banked_buffer_head at the SAME witnesses, given the active frame's placed buffer at t
   and a nondecreasing frame pointer; unplaced iterations are a local callback. *)
Lemma bb_same_step {F}(start s t:state 64 F) k:
mapped s ->banked_buffer_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
(forall ev,active_child t ev ->placed_frame_buffer t ev) ->
(forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
(unplaced_iteration s t k ->banked_buffer_head start t) ->banked_buffer_head start t.
Proof.
intros M(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks & Buf & fp & Fp & Chk)Arena Run Work BufT Mono Rest.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt.
pose proof Bt as(fp' & Fp' & _).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(parked_buffers_observed s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.

Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz7f Qzc Qz80 Qz81 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.

(* banked_buffer_head already gives the buffered frame at dec_clock x. *)
Lemma bb_live_of_head {F}(start x:state 64 F):banked_buffer_head start x ->bb_live start x.
Proof.
intros H;split;[exact H|].
destruct H as(ev & rec & tail & root & stack & Live & Nest & _ & _ & _ & Buf & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Live)|exact Buf]]].
Qed.

(* Seed: a singleton root with its placed buffer is a banked buffer head (the chain is trivially true). *)
Lemma singleton_buffered {F}(start s:state 64 F):root_structure s ->allocated_launch_head start s ->
(forall ev,active_child s ev ->placed_frame_buffer s ev) ->banked_buffer_head start s.
Proof.
intros(p & r & E & R & Tag)(ev & rec & tail & root & stack & S & Nest & Ch & Launch)Buf.
destruct(proj1 S)as(Ev & Cur & _);unfold active_child in Ev;rewrite E in Ev;injection Ev as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
pose proof(Buf p E)as Bp;pose proof Bp as(fp & Fp & _).
exists p,r,[],root,stack;split;[exact S|split;[exact Nest|split;[exact Ch|split;[exact Launch|split;[reflexivity|split;[exact Bp|]]]]]].
exists fp;split;[exact Fp|reflexivity].
Qed.

Import Qz18b3 Qz18ae Qz1898 Qz1959 Qz1b72 Qz18ad Qz1ba3 Qz1374 Qz60b Qz23 Qz450 Qz1893 Qz1b73 Qz186f Qz31b Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb3.

(* The residual local step of the combined induction. *)
Definition bb_steps {F}(start:state 64 F) lower:=forall head x y j,
reached Qz1e.entry_call start driver head ->driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->banked_buffer_head start y.

(* Both group 4 driver facts from one induction: banked_prefixes and buffered_heads. *)
End Qz1f4e.

Module Qz1f4f.
Import Qz1828.
Import Qzcb8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz5d5 Qz1da Qz5 Qz3 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz23 Qz2ac.
Import Qz1f4c Qz1b9a Qz1400 Qzcc1 Qz31b Qz1f4e Qz1874 Qz1959 Qz2e5 Qz1f4d Qz127b Qz6f6.
Import panLang.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Lemma canonical_driver_meter input ctxt s0 k b sys fin lower rv head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->system_call_entry beacon_args b sys ->
reached Qz1e.entry_call start body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys driver head ->
exists n,reflected_potential 1 head=Some n /\ n<=30000002.
Proof.
intros D start Site Entry At U P Cut Run H.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(first_beacon_driver_entries input ctxt s0 k sys fin rv lower D At Run Cut U P)
as(b' & first & frame & rec & fee & n & B & R & Order & _ & _ & Entries).
assert(b'=b)by exact(unique_beacon_call_state start b' b (proj1 M) B Site);subst b'.
assert(first=sys).
{ destruct Order as[E|Before];[exact E|exfalso].
destruct beacon_call_shape as(S & A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args)after_beacon)b body first)
by(rewrite <-A,<-S;exact R).
destruct(direct_system_entry_canon beacon_args after_beacon b first (path_mapped _ _ _ _ M Site) R')as(en & _ & _ & E & W).
assert(en=sys)by exact(system_call_entry_unique _ _ _ _ E Entry);subst en.
destruct W as[<-|(v & mid & t & Ev & _ & Cl & _ & Rs)];[lia|].
pose proof(path_clock_bound _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev);lia. }
subst first;destruct(Entries head H)as(_ & _ & Meter & Max & _);exists n;split;[exact Meter|lia].
Qed.

Lemma beacon_seed_buffer {F}(start head:state 64 F):
(exists n,reflected_potential 1 head=Some n /\ n<=30000002) ->
(forall ev,active_child head ev ->placed_frame_buffer head ev) ->
banked_launch_head start(initial_frames head) ->banked_buffer_head start(initial_frames head).
Proof.
intros(n & Pot & _) Buf B.
apply(singleton_buffered start(initial_frames head)(singleton_meter_structure head n Pot)(banked_head_allocated _ _ B)).
exact Buf.
Qed.

Import Qz188e Qz1376 Qzf0d Qzd4 Qz1898 Qz1be6 Qz1b67 Qz1981 Qz3b9 Qz1980 Qz136c Qz54 Qze3.

(* The root has no suspended ancestors. A fresh deletion table has no
   relocated array to reserve, so only its physical placement is needed. *)
Definition beacon_packet_fields {F}(head:state 64 F):=
forall ev rec,active_child head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
exists l,full_packet head ev rec /\bank_placement head ev rec l /\gas_cell head ev 88=panSem.Word l /\
(forall a,owned_packet_cell head ev a ->scratchStart<=w2n a) /\
gas_cell head l 16=panSem.Word(n2w 4) /\
(forall data,gas_cell head l 0=panSem.Word data ->scratchStart<=w2n data).

Theorem beacon_packet_seed input ctxt s0 k lower head bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start driver head ->lower<=clock head ->
(exists n,reflected_potential 1 head=Some n /\ n<=30000002) ->
root_operand_placement head ->runtime_tables_owning head bs tx msg fence first owns ->
beacon_packet_fields head ->reserved_full_head start(initial_frames head) bs tx msg fence first.
Proof.
intros D start U P At Time (n & Credit & _) Place Rt Fields.
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(singleton_meter_structure head n Credit)as Root.
pose proof(singleton_banked start(initial_frames head)Root
(allocated_root_seed input ctxt s0 k lower head D Un Pn At ltac:(lia) Root Place))as B.
split.
- apply(root_full_head start(initial_frames head)Root B).
intros ev rec Ev Cur.
destruct B as(ev0 & rec0 & tail & root & stack & S & N & Ch & L & Pk).
pose proof S as((A0 & C0 & _) & _).
unfold active_child in A0,Ev;rewrite Ev in A0;injection A0 as <-;rewrite Cur in C0;injection C0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Fields ev rec Ev Cur)as(l & Ph & Pl & L88 & _).
assert(Mi:mapped(initial_frames head))by exact Mh.
destruct(packet_mg_transfer head(initial_frames head)ev rec eq_refl Mh Mi Ph)as(Pi & _).
exists l;split;[exact S|split;[split;[exact Pi|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Pl|exact L88]]].
- intros ev rec tail(E' & R' & Ch).
pose proof Root as(p & r & E & R & Tag).
assert(E2:FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))by exact E'.
assert(R2:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by exact R'.
rewrite E in E2;injection E2 as <-;rewrite R in R2;injection R2 as <-.
pose proof(chain_determined(initial_frames head)p r _ Ch _(spill_root(initial_frames head)p r Tag))as Eq;injection Eq as ->.
assert(Ri:runtime_tables_owning(initial_frames head)bs tx msg fence first owns).
{ apply(runtime_tables_heap_frame head(initial_frames head)bs tx msg fence first owns Rt eq_refl eq_refl);
intros;reflexivity. }
apply(reserved_scratch_frame (initial_frames head) bs tx msg fence first owns p r Ri).
destruct(Fields p r E R)as(l & _ & _ & _ & Scr & _);exact Scr.
Qed.
End Qz1f4f.

Module Qz1f50.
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
Import Qz5 Qz1f41 Qz1efa Qz1684 Qz184e Qz1466 Qzc08 Qzed2 Qz156b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* Both row lists may include unrelated tables.  Retain exactly those
   addresses in the intersection of the replay registries. *)
Theorem floored_rows_meet {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R:
let Rows:=floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
Rows L ->Rows R ->
exists keep,Rows keep /\forall q,List.In q keep ->List.In q L /\List.In q R.
Proof.
intros Rows (prior & (rn & A) & Floor) (other & (rn' & B) & _).
destruct(intersect_storage s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A)) (ex_intro _ rn'(ex_intro _ R B)))as(small & Meet & Spec).
destruct Meet as(m & all & Key & Cap & Dir & Hist & RM & OH & _).
destruct A as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct B as(_ & _ & _ & _ & _ & _ & Ext' & Cv').
destruct(registered_sublist small L)as(keep & I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj1(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+ intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
* intros q Hit;exact(Each q(Sub q Hit)).
* intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
* intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+ intros p Reg;destruct(Cv _ (proj1(proj1(Spec p)Reg)))as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;apply I in Hit as(J & Reg);split;[exact J|].
destruct(Cv' _ (proj2(proj1(Spec _)Reg)))as(r & K & Eq).
destruct RM as(hp & old & fresh & warm & Lay).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(proj1(proj1(Ext' hp old fresh warm Lay))r(in_or_app _ _ _(or_introl K))))as T.
now rewrite <-(reusable_address_unique s hp hp r q T Q Eq).
Qed.
End Qz1f50.

Module Qz1f51.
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

Import Qz18c7 Qz1bf8 Qz1bf7 Qzd4 Qz3 Qz1 Qz1893 Qz1899 Qz188a Qz189f Qz4a Qz18c6 Qzde Qz1376 Qz127b Qz1b29 Qz18 Qz1350 Qz5 Qz1368 Qz12c1 Qz63 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* Only the current record and words above ev are needed by the meter.
   The vector may have moved to the heap on any earlier LOG. *)
Definition log_watch (ev rec a:word 64):=
(exists off,off<64 /\a=(rec+n2w off)%w) \/w2n ev<=w2n a.

Lemma log_watch_owned {F}(s:state 64 F) ev rec:
frame_record ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
owned_merge_log s ev(log_watch ev rec).
Proof.
intros Fe Rlo (tab & keys & nodes & ord & cap & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply frame_slot_offset;cbn in I;change(dimword 64)with 18446744073709551616 in *;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in *;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1 & S2).
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[(off & Off & E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in * by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+ destruct(S2 Low (c-1)ltac:(lia))as((hp & _ & End & Limit) & _).
change(w2n heap_limit)with scratchStart in Limit;lia.
+ specialize(S1 High);lia.
- lia.
Qed.

Import Qz188e.
Lemma watched_header {F}(s t:state 64 F)ev rec l:
owned_merge_log s ev(log_watch ev rec) ->gas_cell s ev 88=panSem.Word l ->
gas_cell t ev 88=panSem.Word l ->
(forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i) ->
owned_merge_log t ev(log_watch ev rec).
Proof.
intros (l0 & data & count & cap & Old & (V0 & V8 & V16) & Rest) L T Keep.
rewrite L in Old;injection Old as <-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.


Definition watched_logs {F}(s:state 64 F)ev rec l:=
(w2n rec+104<=w2n l /\owned_merge_log s ev(log_watch ev rec)) /\
bank_placement s ev rec l /\gas_cell s ev 88=panSem.Word l.

Lemma watched_logs_start {F}(s:state 64 F)ev rec tail l:
frame_record ev ->xinv ev rec tail l s ->watched_logs s ev rec l.
Proof.
intros Fe (S & (Act & _) & Pl & L).
split;[split;[|exact(log_watch_owned s ev rec Fe (executing_stack_floor s ev rec S) Act)]|exact(conj Pl L)].
destruct Act as(tab & keys & nodes & ord & cap & size & stride & _ & _ & (O1 & O2 & O3 & O4 & _) & _ & Rb & Lh & _).
specialize(Lh l L);lia.
Qed.

Definition log_meter {F}(en:state 64 F) ev rec l (s:state 64 F):=
(executing_stack_state s ev rec /\watched_logs s ev rec l) /\placed_frame_buffer s ev /\guest_arenas s /\
observed_equal en s ev rec /\metered_stack en s ev rec.

Lemma append_meter {F}(en s t:state 64 F)ev rec l entry rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->log_meter en ev rec l s ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
log_meter en ev rec l t.
Proof.
intros M Fe Gap E Log ((Sx & (Lo & Own) & Plx & L88) & Bf & Ba & Obs & Gas) Run.
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Ba as(cursor & fb & sb & (Hc & Fb & Sb) & (A1 & Lim & A3 & A4 & A5 & Ac & A7 & A8)).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,log_watch ev rec a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[(i & I & ->)|Hi];right;[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
change scratchStart with (w2n heap_limit) in Lim.
destruct(append_scratch_protected s t ev entry cursor rv (log_watch ev rec) M Fe Hc Lim Band
ltac:(right;rewrite Off by lia;lia) Own E Log Run)as(OwnT & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;exact A).
assert(Kg:forall k,List.In k append_kept_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(append_keeps_key s t _ k(proj1 M)I Run)).
assert(St:executing_stack_state t ev rec).
{ apply(executing_stack_keys s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;left;exists off;split;[exact O|reflexivity]. }
split.
- split;[exact St|split].
+ exact(conj Lo OwnT).
+ split.
* intros b0 c0 B0 C0;apply Plx;unfold gas_cell in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
* unfold gas_cell in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(buffer_fields_transfer s t ev);[apply Kg;cbn;tauto|intros i I;unfold gas_cell;apply Kev;unfold buffer_offset in I;rewrite Off by lia;lia|exact Bf]|].
split.
+ destruct Own as(l0 & data & count & c & L0 & Words & Sl & Lp & Pos & Fit & Span & _).
assert(Fls:frame_log_storage s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(append_frame_log s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop & (d & n & c' & Hst & Hi & _) & _ & Growth & Alg & _).
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
specialize(Alg Ac);repeat split;try lia;assumption.
+ split.
* intros a A;rewrite Keep;[exact(Obs a A)|destruct A as([L|Hi] & _);[now left|right;lia]].
* refine(metered_fields en s t ev rec Gas St _);intros i I;apply Kev;rewrite Off by lia;lia.
Qed.
End Qz1f51.

Module Qz1f52.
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

Import Qz2ef Qze6b Qz1f51 Qz1bf8 Qz1bf7 Qz165e Qzd4 Qz3 Qz1899 Qzf98 Qz4a Qzde Qz2c8 Qz1abc Qz1b26 Qz1b27 Qz1b2b Qz1b36 Qz18 Qz1374 Qz67 Qz1b1e Qz2ac Qz1011 Qz31e Qz81 Qz479 Qze3 Qz5 Qz1e Qz1895 Qz173 Qz4f.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Lemma watched_transfer {F}(x t:state 64 F)ev rec l:
frame_record ev ->watched_logs x ev rec l ->
(forall i,List.In i[8;88;232] ->gas_cell t ev i=gas_cell x ev i) ->
(forall a,w2n rec+104<=w2n a<w2n ev ->memory t a=memory x a) ->
watched_logs t ev rec l.
Proof.
intros Fe ((Low & Own) & Pl & L) K W.
assert(Lt:gas_cell t ev 88=panSem.Word l)by(rewrite K by(cbn;auto);exact L).
split;[split;[exact Low|]|split;[intros b c B C;apply Pl;rewrite<-K by(cbn;auto);assumption|exact Lt]].
refine(watched_header x t ev rec l Own L Lt _).
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I;apply W;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma log_meter_calls {F}(start en:state 64 F) ev rec l:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_op_log)en ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,log_boundary f=true ->calls_here site f args ->
preserves_invocation(function_body guestFn_op_log)en(log_meter en ev rec l)site f args.
Proof.
intros Ms Root M Fe Gap site f args B Here x p ls rt r t At((Sx & Logs) & Bf & Ba & Ox & Gx)Enter Body Fl.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(log_calls_observed start en rec [] ev rec [] Cs Root M (single_frame ev rec Fe Gap) site f args B Here x p ls rt r t At
(conj Sx(conj Bf(conj Ba Ox)))Enter Body Fl)as(St & Bt & At' & Ot).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(executing_stack_floor x ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Finish:watched_logs t ev rec l ->metered_stack en t ev rec ->log_meter en ev rec l t)
by(intros A G;exact(conj(conj St A)(conj Bt(conj At'(conj Ot G))))).
assert(Same:memory t=memory x ->log_meter en ev rec l t).
{ intro Mem;apply Finish.
- apply(watched_transfer x t ev rec l Fe Logs);intros;unfold gas_cell;now rewrite Mem.
- refine(metered_fields en x t ev rec Gx St _);intros;unfold gas_cell;now rewrite Mem. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->log_meter en ev rec l t).
{ intros Name.
assert(Se:stack_effect f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct Logs as((Low & Own) & Pl & L).
destruct(placement_stack_writer _ en ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Pl L))Enter Body Fl)as(_ & Pt & Lt).
apply Finish.
- split;[split;[exact Low|]|exact(conj Pt Lt)].
refine(watched_header x t ev rec l Own L Lt _).
destruct Own as(l0 & d & n & c & P & _ & _ & Top & _);rewrite L in P;injection P as <-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:kept_class ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:bank_apart x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(packet_stack_writer _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- refine(metered_writer _ en ev rec M Fe Gap site f args _ Here x p ls rt r t At Gx Enter Body Fl).
destruct Name as[->|[->| ->]];[left|right|left];reflexivity. }
apply member_name_in in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(reader_keep x t _ args p ls rt r log_reader_names(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & _ & _ & _ & _ & Mem & G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached Qz1e.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
apply Finish.
+ apply(watched_transfer x t ev rec l Fe Logs).
* intros i I;unfold gas_cell;apply Hz;[rewrite Off by(cbn in I;intuition lia);lia|..];
intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in I;intuition lia);cbn in I;intuition lia.
* intros a Range;apply Hz;[lia|..];intro Eq;subst a;rewrite Off in Range by lia;lia.
+ exact(metered_expansion start en ev rec Ms Fe Gap u t amount rv Hit Mu Gx Sx Bf Ba Arg Small Body).
- exact(Same(proj1(reader_keep x t _ args p ls rt r static_check_reader(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.
End Qz1f52.

Module Qz1f53.
Import Qz1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b61 Qz2c5 Qze86 Qzde Qz172e Qz172f Qz50 Qz4a Qzd4 Qz473 Qz2c2 Qz8b1 Qz18 Qz1e Qze1 Qz81 Qz31e Qz1010 Qz3dc Qz54 Qz186f Qz5 Qz3 Qze3 Qz718 Qze76 Qzf2.
Open Scope N_scope.

Import Qz1b62 Qz1971 Qz197a Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.




(* At this particular call site the modular-division frame also follows from
   scratch placement. No per-precompile side condition is left to the driver. *)
Theorem reached_precompile_handle input ctxt s0 k site x child args b ls rt outcome y off :
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
reached Qz1e.entry_call (set_clock k s0) site x ->
calls_here site (strlit "run_precompile") args ->
Qz81.entry_call x (strlit "run_precompile") args b ls rt ->
active_child x child -> frame_record child -> (off=168 \/ off=176) ->
evaluate (b,set_locals ls (dec_clock x))=(outcome,y) -> finish_or_error outcome ->
gas_cell y child off = gas_cell x child off.
Proof.
intros D At Call Entry Active Fr Off Run Flow.
assert (C : code (set_clock k s0)=guest_table) by exact (evaluate_decls_functions _ guestAst s0 D).
pose proof (path_code _ _ C _ _ At) as Code.
assert (Body : b=precompile_dispatch).
{ rewrite (Qz1218.entry_body x _ _ _ _ _ Code Entry); reflexivity. }
subst b.
assert (High : scratchStart<=w2n (child+n2w off)%w).
{ destruct Fr as (Low & Bound & _); change scratchEnd with 2965299200 in Bound.
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616; lia); lia. }
exact (initialized_dispatch_keeps_observed_cell input ctxt s0 k site x args ls rt child (child+n2w off)%w
outcome y D At Call Entry Active Fr High (or_intror (ex_intro _ off (conj (or_introl Off) eq_refl)))
(modexp_division_frame _ High) Run Flow).
Qed.
End Qz1f53.

Module Qz1f54.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz618 Qzaaf Qz31e Qz3e4 Qz17a Qz4e8 Qz3d2 Qz450 Qz8af Qz4a Qzd4 Qz36d Qz321 Qze0 Qze3 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qz1 Qz23 Qz5d5 Qz1c7 Qz2b5.
Import Qz55 Qz54 Qz1da Qz1b74 Qz611 Qzd0e Qzd04 Qzaae Qzd08 Qz6b4 Qz60e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzdc0 Qze38 Qzaad Qz616 Qz4f5 Qz56.
Import Qz1e18 Qz18b0 Qz31f Qz318 Qz1ea3 Qz1d4c Qzab0 Qzf0d Qz1d30 Qz159 Qzd3 Qz149 Qz4f Qz8b1 Qz50.
Definition delegation_name(f:funname):=bool_decide(f=strlit "set_delegation").
Example delegation_body_origin:
forallb(declaration_origin delegation_body_test delegation_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delegation_body_test(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegation_reached_memory {F}(en entry:state 64 F):
code en=guest_table ->reached depth_prepare en deleg_body entry ->memory_globals entry=memory_globals en.
Proof.
intros C At;destruct delegation_body_origin as(Decl & Parents).
destruct(reached_incoming delegation_body_test(fun _=>false)delegation_name Decl Parents
depth_prepare en entry deleg_body C eq_refl eq_refl At eq_refl)
as(site & caller & Prior & _ & [No|(f & args & ls & rt & Tag & Here & Call & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exact(delegation_entry_memory en caller site args C Prior Here).
Qed.

Definition depth_recipient_words {F}(en:state 64 F)msg:=exists key hp,
heap_ptr_at en hp /\w2n msg+176<=w2n hp /\sourceBase<=w2n key /\w2n key+27<=w2n hp /\gas_cell en msg 32=Word key.




Theorem depth_recipient_seed {F}(en entry:state 64 F)ev msg:
mapped en ->active_child en ev ->memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
reached depth_prepare en deleg_body entry ->depth_recipient_words en msg ->authorization_recipient_seed entry.
Proof.
intros M E Dom Cell At(key & hp & Ptr & Bound & Low & High & Slot).
pose proof(delegation_reached_memory en entry (proj1 M)At)as Data.
assert(Mem:memory entry=memory en)by exact(f_equal fst Data).
assert(Gl:globals entry=globals en)by exact(f_equal snd Data).
assert(R:eval entry authorization_msg=Some(ValWord msg)).
{ change(eval entry(frame_slot 112)=Some(ValWord msg));apply(frame_slot_read entry ev 112 msg);
[rewrite Gl;exact E|rewrite(reached_domain _ _ _ _ At);exact Dom|unfold gas_cell;rewrite Mem;exact Cell]. }
exists msg,key,hp;split;[exact R|split;[unfold heap_ptr_at;rewrite Gl;exact Ptr|split;[exact Bound|split;[exact Low|split;[exact High|unfold gas_cell;rewrite Mem;exact Slot]]]]].
Qed.
End Qz1f54.

Module Qz1f55.
Import Base.
Import words alignment.
Import lemmas.

Import panSem.
Import SourceSemantics Parameters.
Import Qzde Qz18 Qz4a.
Open Scope N_scope.
Lemma frame_record_slot_domain {F} (s:state 64 F) parent :
mapped s -> frame_record parent ->
forall i,i+8<=280 ->i mod 8=0 -> memaddrs s (parent+n2w i)%w.
Proof.
intros [_ D] (Low & Hi & Al) i Fit Mod;rewrite D.
change (2952790016<=w2n parent) in Low;change (w2n parent+280<=2965299200) in Hi.
apply aligned_iff in Al;change (w2n parent mod 8=0) in Al.
pose proof (frame_slot_offset parent i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n parent+i-sourceBase)/8);split.
- change ((parent+n2w i)%w=(n2w sourceBase+n2w ((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (parent+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
End Qz1f55.

Module Qz1f56.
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
Import Qz3 Qz5 Qz4a Qz50 Qz51 Qz1c Qz1c6 Qzce2 Qz1 Qzcd1 Qzc01 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzce3.
Import Qz1612 Qzd1b Qz1771 Qz64e Qz8f Qz378 Qz18.
Import extra.
Import alist.
Lemma normal_discard_result {F} f args (s t:state 64 F) r:
evaluate(panLang.Call(Some(None,None)) f args,s)=(r,t) ->normal_control r ->r=None.
Proof.
intros E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[[| | | |v| |]|]u];try solve[injection E as <- <-;contradiction].
destruct(negb _);injection E as <- <-;[contradiction|reflexivity].
Qed.
Theorem history_ancestor_sparse_frame {F}(s t:state 64 F) bs frame r:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 ->
(forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
evaluate(history_ancestor_call,s)=(r,t) ->normal_control r ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bl Fit Cells Run Good Held;pose proof(normal_discard_result _ _ s t r Run Good)as ->.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(O:has_word en(strlit "offset")(n2w 1))by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
exact(proj2(ancestor_return_word_frame en z bs (n2w 1) a val Bl O Fit (Cells a Own) Body)).
Qed.
End Qz1f56.

Module Qz1f57.
Import finite_map.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1451 Qze0 Qzc5b Qz144d.
Import Qz1452 Qz1453 Qz1f56 Qzd1b Qzc49 Qz17c Qz1443.
Import Qz1454 Qz105f Qz19d6 Qz192f.
Theorem lexical_six_beacon_writers input ctxt s0 k b s low bs frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start beacon_call_site b ->
allocated_through low(globals b) ->(forall a,cells frame a ->w2n a+8<=low) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 ->
(forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
caller_path(bind_key(strlit "txroot"))tx_root_allocation s beacon_call_site b ->
lexical_frame_calls beacon_call_site b (fun u=>holds frame(memory u))six_beacon_writers ->
holds frame(memory b) ->holds frame(memory s).
Proof.
intros D start Sites At Floor Bound Bl Fit Apart Cut Other Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
apply(lexical_prefix_frame beacon_call_site b frame contextual_memory (bind_key(strlit "txroot")) contextual_allows
tx_root_allocation s beacon_call_site b C);try assumption;try apply lr0;try exact contextual_prefix_checked.
- intros p H;apply frame_at_lexical_site;apply Bool.orb_true_iff in H as[Lit|Pure];[apply literal_ancestor_exact in Lit;subst p|exact(memory_only_control_sound _ _ _ _ Pure)].
intros u v r Site Run Good Own.
destruct(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) beacon_call_site b _ u C eq_refl Site)as(_ & Same).
apply(history_ancestor_sparse_frame u v bs frame r (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Site)));try assumption;rewrite Same;exact Bl.
- intros site caller f args body ls rt Trace Here Check Entry.
pose proof(lreach_reached _ _ _ _ Trace)as Visit.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
apply Bool.orb_true_iff in Check as[W|Reader].
2:{ exact(call_at_lexical_site beacon_call_site b _ (returning_memory_reader 8) site caller f args body ls rt C
(returning_memory_reader_sound beacon_call_site b frame 8 C) Trace Here Reader Entry). }
pose proof Entry as(vs & _ & Lookup & _);rewrite(lreach_code _ _ _ _ C Trace)in Lookup.
apply Bool.orb_true_iff in W as[Paid|Fresh].
+ destruct(bool_decide(f=strlit "decode_transaction"))eqn:Test.
* apply bool_decide_spec in Test;subst f.
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
assert(Eq:body=function_body guestFn_decode_transaction)by(eapply(mapped_body b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(beacon_decode_transaction_frame input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
* apply(Other site caller f args body ls rt Trace Here);[unfold six_beacon_writers;rewrite Paid,Test;reflexivity|exact Entry].
+ apply bool_decide_spec in Fresh;subst f.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
assert(Eq:body=function_body guestFn_state_fresh_tx)by(eapply(mapped_body b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(beacon_fresh_transaction_frame input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
Qed.
End Qz1f57.

Module Qz1f58.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Import Qz1926 Qz1927 Qz1773 Qzd4 Qz8c Qz1c5 Qz362 Qz378.
Import Qz1928 Qz1929 Qz192a Qz144e Qze0 Qzc5b Qz144d Qz1450 Qz192b Qz1900 Qz18ff.
Import Qz1453 Qz19d4 Qz19d5 Qz17c Qzc49 Qz64f.
Import Qz1454 Qz1f57 Qz19d6 Qz8f2 Qz101e.
Definition located_withdrawal_obligation {F}(start:state 64 F)
(obligation:state 64 F ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->Prop):=forall block b site caller args pl arr mark n (bo bs:word 64),
reached Qz1e.entry_call start block_body block ->lreach block_body block site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Some args=List.nth_error execute_builder_args 2 ->
reached block_body block beacon_call_site b ->lreach beacon_call_site b site caller ->has_word b(strlit "pl")pl ->
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->allocated_through(w2n bo+88)(globals b) ->
w2n(pl+n2w 56)%w+8<=w2n bs ->w2n bs+80<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr ->
w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->
holds(execution_withdrawal_frame pl arr mark n)(memory b) ->
obligation b bo bs pl arr mark n.
Definition located_withdrawal_writers {F}(start:state 64 F):=
located_withdrawal_obligation start (fun b bo bs pl arr mark n=>
lexical_frame_calls beacon_call_site b (fun u=>holds(execution_withdrawal_frame pl arr mark n)(memory u))six_beacon_writers).
Theorem located_withdrawal_prefix input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->located_withdrawal_writers start ->withdrawal_prefix_frame start.
Proof.
intros D start Sites Writers block b s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held.
destruct(builder_withdrawal_key_order input ctxt s0 k block site caller args pl arr D Sites At Path Here Pl Ptr)as(bs & Block & Before & After & Key).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) block_body block _ b (path_code _ _ C _ _ At) eq_refl Reach)as(_ & Same).
assert(Bs:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by(now rewrite Same).
apply(lexical_six_beacon_writers input ctxt s0 k b s (w2n bo+88) bs (execution_withdrawal_frame pl arr mark n) D Sites (reached_trans _ _ _ _ _ _ At Reach) Floor).
- intros a Own;specialize(Below a Own);lia.
- exact Bs.
- pose proof(w2n_lt arr);lia.
- intros a [Eq|(j & J & [->| ->])].
+ change(a=(pl+n2w 56)%w)in Eq;subst a;left;lia.
+ right;rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt mark);lia);lia.
+ right;unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt mark);lia);lia.
- exact Cut.
- assert(Trace:lreach beacon_call_site b site caller)by(exact(lexical_route_append _ _ _ _ _ _ (caller_path_lexical _ _ _ _ _ Cut) Rest)).
assert(Pb:has_word b(strlit "pl")pl).
{ unfold has_word in *;rewrite(lreach_lkeep (strlit "pl") beacon_call_site b site caller ltac:(vm_compute;reflexivity) Trace)in Pl;exact Pl. }
exact(Writers block b site caller args pl arr mark n bo bs At Path Here Which Reach Trace Pb Ptr Bo Bs Floor Before After Key Room Gap Held).
- exact Held.
Qed.
End Qz1f58.

Module Qz1f59.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.

Import Qz4a Qz15b5 Qz1615.
(** The two payload word values are part of every catalog. Their ownership
    follows by extending the catalog's protected prefix below its directory. *)
Lemma payload_catalog_slots {F}(s:state 64 F)bo arr pl rows n bs ws:
w2n pl+64<=w2n bo ->catalog s bo arr pl rows n bs ws ->
forall c,c=ws \/c=(pl+n2w 48)%w \/c=(pl+n2w 56)%w ->catalog s bo arr pl rows n bs c.
Proof.
intros Order C.
pose proof C as((_ & PlLow & Fit & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _).
assert(Word:forall off,16<=off<=56 ->catalog s bo arr pl rows n bs (pl+n2w off)%w).
{ intros off Bound;apply(prior_catalog_at_earlier_word s bo arr pl rows n bs ws _ C);
rewrite frame_slot_offset by(pose proof(w2n_lt bo);lia);lia. }
intros c [-> | [-> | ->]];[exact C|apply Word;lia|apply Word;lia].
Qed.
End Qz1f59.

Module Qz1f5a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qzdcf Qzd6f Qzd6e Qzc09 Qz3 Qz1 Qz18 Qz1e Qz159 Qz4f Qzd5b Qzc08 Qz670 Qz378 Qz6a5.
Open Scope N_scope.
Import Qz1034 Qz1037 Qzd6d Qz8c5 Qzd4 Qz184 Qz4a.
Import Qz1038 Qzdcd Qzd57 Qzd52.
Theorem journal_passive_rows {F}(s t:state 64 F)w bo arr idx suffix stop hp next:
withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->
heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
journal_older_frame s t hp(w_log w) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros St (Order & Low & Room & Rows & h & a & d & e & Ph & Top & Group) Hp Next Grow D B Frame.
unfold heap_ptr_at in Ph;rewrite Hp in Ph;injection Ph as <-.
destruct St as(old & aa & dd & ee & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _).
assert(End:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Order|split;[exact Low|split;[exact Room|split]]].
- apply(passive_rows_frame s t w suffix stop Rows End D);intros b n cell [(-> & ->)|(-> & ->)] [L H];apply Frame;lia.
- exists next,a,d,e;split;[exact Next|split;[lia|]].
eapply(group_older_frame s t hp next _ _ Group Grow D B);intros x Bound Away;apply(Frame x Bound).
apply(Away(w_log w)journal_bytes);left;unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8.
Qed.
End Qz1f5a.

Module Qz1f5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qz1038 Qz1f5a Qzdd7 Qzdd6 Qz8f.
Theorem withdrawal_jset_passive {F}(s t:state 64 F)bo arr idx w dest key val ret suffix stop:
mapped s ->withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(journal_passive_rows s en w bo arr idx suffix stop hp next State Passive H Hn (proj1 Span) D B Write)as Entry.
pose proof(withdrawal_set_passive_rows en fin bo arr idx w suffix stop dest key val rv (path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(passive_withdrawal_state(state_frame t)w bo arr suffix stop);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_passive_return {F}(s t:state 64 F)bo arr idx w f key v addr val suffix stop:
mapped s ->withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:passive_withdrawal_state en w bo arr suffix stop)by(exact Pass).
change(passive_withdrawal_state z w bo arr suffix stop);destruct f;
first[exact(withdrawal_set_passive_rows en z bo arr idx w suffix stop _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_passive en z bo arr idx w _ addr val rv suffix stop M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f5b.

Module Qz1f5c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Import Qz102d.
Open Scope N_scope.
Import Qz1038 Qzdf1 Qz4f5.
Import Qz10e9 Qz10ea Qz107e.
Inductive withdrawal_layout_kind:Type:=
| PassiveLayout (suffix stop:word 64)
| ActiveLayout (payload rows count:word 64)(builder:builder_region)
| IndexedLayout (payload rows count buf:word 64).
Definition withdrawal_row_layout {F} layout (s:state 64 F)w bo arr:=
match layout with
| PassiveLayout suffix stop=>passive_withdrawal_state s w bo arr suffix stop
| ActiveLayout pl rows n builder=>active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder
| IndexedLayout pl rows n buf=>active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
active_builder_index s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf
end.
Lemma active_layout_same {F}(s t:state 64 F)pl rows n bo arr w builder:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_row_layout (ActiveLayout pl rows n builder)s w bo arr ->
withdrawal_row_layout (ActiveLayout pl rows n builder)t w bo arr.
Proof.
intros M G D B Gr;apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite M,G|exact D|exact B].
Qed.

Lemma indexed_layout_same {F}(s t:state 64 F)pl rows n bo arr w buf:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_row_layout (IndexedLayout pl rows n buf)s w bo arr ->
withdrawal_row_layout (IndexedLayout pl rows n buf)t w bo arr.
Proof.
intros M G D B (Group & Index);split;[exact(active_layout_same s t pl rows n bo arr w (BuilderKeyBuffer buf) M G D B Group)|].
pose proof Group as(hp & old & fresh & H & A & Hi & _).
apply(index_older_frame s t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)(BuilderKeyBuffer buf) hp hp buf Group H);
try assumption;try lia;try now rewrite G;try solve[intros;now rewrite M].
all: try solve[unfold heap_ptr_at;rewrite G;exact H].
all: try solve[split;lia].
intros x _ _;exact(f_equal (fun m:word 64 -> _=>m x) M).
Qed.
End Qz1f5c.

Module Qz1f5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qzd71 Qz18 Qz1e Qz5 Qz3 Qz6a4 Qzd6e Qzd60 Qz54 Qz1 Qzc08 Qz6a5.
Theorem active_withdrawal_address_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder (block:bool) spec dest key value ret:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->record_key_size spec=20 ->
gas_cell s (if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros Group In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(proj1(active_record_set s t bs pl rows n bo arr tx log builder block spec dest key value ret Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia) _ Run)).
rewrite Width;exact(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary withdrawal_three_address_set {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret:
withdrawal_tables s bo arr idx w ->
active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w) log builder ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t (w_bs w) pl rows n bo arr (w_ts w) log builder.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest) Group Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(active_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ true account_index_table _ key value ret Group
ltac:(apply in_or_app;right;left;reflexivity) eq_refl Block Lo ltac:(lia) M T K V Run).
- exact(active_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 8 20 24 32) _ key value ret Group
ltac:(left;reflexivity) eq_refl Read Lo ltac:(lia) M T K V Run).
- exact(active_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 16 20 24 32) _ key value ret Group
ltac:(right;left;reflexivity) eq_refl Write Lo ltac:(lia) M T K V Run).
Qed.
End Qz1f5d.

Module Qz1f5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qz1038 Qz1f5a Qzdd7 Qzdd6 Qz8f.
Import Qzd64 Qz1192 Qz1f5d.
Theorem withdrawal_jset_active {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->active_block_transaction_tables t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
pose proof(withdrawal_three_address_set en fin pl rows n bo arr idx w _ builder dest key val rv In Entry Dest Lo Bound (path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(active_block_transaction_tables(state_frame t)(w_bs w)pl rows n bo arr (w_ts w)(w_log w)builder);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_active_return {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
active_block_transaction_tables t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:active_block_transaction_tables en (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder)by(exact Pass).
change(active_block_transaction_tables z (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder);destruct f;
first[exact(withdrawal_three_address_set en z pl rows n bo arr idx w _ builder _ addr val rv S PassEn D Lo End M eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_active en z bo arr idx w _ addr val rv pl rows n builder M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f5e.

Module Qz1f5f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qzd71 Qz18 Qz1e Qz5 Qz3 Qz6a4 Qzd6e Qzd60 Qz54 Qz1 Qzc08 Qz6a5.
Import Qz10f0 Qz10e9.
Theorem indexed_withdrawal_address_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder (block:bool) spec dest key value ret buf:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->
List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->record_key_size spec=20 ->
gas_cell s (if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros Group Index In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(index_across_record_set s t bs pl rows n bo arr tx log builder block spec dest key value ret buf Group In Field M Tab K V
ltac:(rewrite Width;pose proof(w2n_lt bs);lia) _ Index Run).
rewrite Width;exact(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary indexed_withdrawal_three_address_set {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret buf:
withdrawal_tables s bo arr idx w ->
active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w) log builder ->
active_builder_index s (w_bs w) pl rows n bo arr (w_ts w) log builder buf ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t (w_bs w) pl rows n bo arr (w_ts w) log builder buf.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest) Group Index Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(indexed_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ true account_index_table _ key value ret buf Group Index
ltac:(apply in_or_app;right;left;reflexivity) eq_refl Block Lo ltac:(lia) M T K V Run).
- exact(indexed_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 8 20 24 32) _ key value ret buf Group Index
ltac:(left;reflexivity) eq_refl Read Lo ltac:(lia) M T K V Run).
- exact(indexed_withdrawal_address_set s t _ _ _ _ _ _ _ _ _ false (Build_record_table 16 20 24 32) _ key value ret buf Group Index
ltac:(right;left;reflexivity) eq_refl Write Lo ltac:(lia) M T K V Run).
Qed.
End Qz1f5f.

Module Qz1f60.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Lemma journal_retains_account_index {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next buf:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->
heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros bs tx log (h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State H Ht Al Span Gl D B W Name Live;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log journal_bytes(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Gr':instance_group t next owns(old++fresh)).
{ apply(group_older_frame s t hp next _ _ Gr (proj1 Span) D B);intros x Earlier Apart';apply(W x Earlier).
apply(Apart' log journal_bytes);left;unfold withdrawal_block_regions;right;right;right;left;right;auto. }
assert(Bo:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;unfold tx,log in *;lia]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
intros h xs ys P B' T' G;unfold heap_ptr_at in P;rewrite Ht in P;injection P as <-.
destruct(record_groups_agree t next next bs tx _ _ old fresh xs ys _ _ Bo Tf Gr' B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(table_contents_frame s t hp next _ _ _ (table_lanes r) _ Content (proj1 Span) Width' eq_refl D B _).
intros b len x Seg Cell;pose proof(instance_span s hp r b len Ready Seg).
unfold contained_word in Cell;apply W;unfold log;lia.
Qed.
End Qz1f60.

Module Qz1f61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qz1038 Qz1f5a Qzdd7 Qzdd6 Qz8f.
Import Qzd64 Qz1192 Qz1f5d.
Import Qz1f5f Qz1f60 Qz107e Qz10e9.
Theorem withdrawal_jset_indexed {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder buf:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->active_builder_index s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->active_builder_index t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf.
Proof.
intros M State Passive Index Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(journal_retains_account_index s en pl rows n bo arr idx w builder hp next buf Passive State H Hn Al Span Gl D B Write Name Index)as Indexed.
pose proof(indexed_withdrawal_three_address_set en fin pl rows n bo arr idx w _ builder dest key val rv buf In Entry Indexed Dest Lo Bound (path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(active_builder_index(state_frame t)(w_bs w)pl rows n bo arr (w_ts w)(w_log w)builder buf);rewrite Frame;exact Out.
Qed.
Lemma withdraw_write_indexed_return {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder buf:
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder ->active_builder_index s (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
active_builder_index t (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf.
Proof.
intros M W Pass Index Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:active_block_transaction_tables en (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder)by(exact Pass).
change(active_builder_index z (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder buf);destruct f;
first[exact(indexed_withdrawal_three_address_set en z pl rows n bo arr idx w _ builder _ addr val rv buf S PassEn Index D Lo End M eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_indexed en z bo arr idx w _ addr val rv pl rows n builder buf M S PassEn Index D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f61.

Module Qz1f62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qz1038 Qz1f5b Qz1f5a.
Import Qz1f5c.
Import Qz1f5e Qz1192 Qzd64.
Import Qz1f61 Qz8b7.
Section PassiveCommit.
Variable layout : withdrawal_layout_kind.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=
withdrawal_tables s bo arr idx w /\withdrawal_row_layout layout s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof. intros E S;destruct layout;change(withdrawal_complete_tables_layout(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@data_stable F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B (St & Pass);split;[exact(withdrawal_tables_same bo arr idx w s t Mem G D B St)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf].
3:{ exact(indexed_layout_same s t pl rows n bo arr w buf Mem G D B Pass). }
2:{ exact(active_layout_same s t pl rows n bo arr w builder Mem G D B Pass). }
destruct St as(hp & a & d & e & H & Rest);assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
eapply(journal_passive_rows s t w bo arr idx suffix stop hp hp);[exists hp,a,d,e;exact(conj H Rest)|exact Pass|exact H|exact Ht|lia|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M (W & P) L H K V Run;split;[exact(withdraw_write_return s t bo arr idx w f key v addr val M W L H K V Run)|
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(withdraw_write_passive_return s t bo arr idx w f key v addr val suffix stop M W P L H K V Run)|exact(withdraw_write_active_return s t bo arr idx w f key v addr val pl rows n builder M W P L H K V Run)|split;[exact(withdraw_write_active_return s t bo arr idx w f key v addr val pl rows n (BuilderKeyBuffer buf) M W (proj1 P) L H K V Run)|exact(withdraw_write_indexed_return s t bo arr idx w f key v addr val pl rows n (BuilderKeyBuffer buf) buf M W (proj1 P)(proj2 P) L H K V Run)]]].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(complete_tables_at_frame_layout u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ (proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(complete_tables_at_frame_layout z t _ _ _ _(direct_return_frame _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.

End PassiveCommit.

Definition withdrawal_complete_tables (suffix stop:word 64) {F:Type} := @withdrawal_complete_tables_layout (PassiveLayout suffix stop) F.
End Qz1f62.

Module Qz1f63.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qz10e9 Qz10e4 Qzc08 Qzc09 Qzc0c Qzc06 Qz107e Qz6a4.
Import Qz118b Qz1e5c Qz1157 Qz114e Qz1180 Qz114c Qz111f Qz1136 Qz1156 Qz18.
Import Parameters.

Theorem withdrawal_catalog_across_journal {F}(s t:state 64 F)pl rows n bo arr idx w hp next buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_tables s bo arr idx w ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t next ->w2n hp<=w2n next<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
w2n log+journal_bytes<=floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M (h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State (h0 & parts & records & zones & Dir & Snap & Live & Floor & Bound & Regions) H Ht Span D B W Name Accounts Limit.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1 Dir)as Ph0;unfold heap_ptr_at in Ph0;rewrite H in Ph0;injection Ph0 as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log journal_bytes(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r & Index & Width & Order & Ready & Apart & Scratch & Protected).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log journal_bytes).
{ left;unfold withdrawal_block_regions;right;right;right;left;right;auto. }
assert(Bo:table_bindings_frame s t bs 80).
{ split;[exact D|intros x [Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]. }
assert(Tf:table_bindings_frame s t tx 72).
{ split;[exact D|intros x [Lo E];apply W;unfold tx,log in *;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q & Frame).
pose proof(instance_span s hp q base len Q Seg)as(_ & LimitQ).
pose proof(Frame log journal_bytes base len Journal Seg)as Out.
unfold contained_word in Cell;unfold segment_apart in Out;apply W;lia. }
destruct(table_groups_data_frame s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D B Bo Tf Keep)
as(Bt' & Tt' & After).
exists next,parts,records,zones;split.
- exact(catalog_directory_journal_frame s t hp next directory parts records zones floor log M Dir Floor Limit Ht (proj1 Span) D B Accounts W).
- split.
+ exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs & ys & X & Y & Old & Separated).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+ split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold heap_ptr_at in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as <-.
destruct(record_groups_agree t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L & Width' & Wide & Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(table_contents_frame s t hp next _ _ _ (table_lanes r) _ Content (proj1 Span) Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(instance_span s hp r base len Ready Seg).
unfold contained_word in Cell;apply W;unfold log;lia.
Qed.
End Qz1f63.

Module Qz1f64.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz8b7.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import Qzd71 Qz18 Qz1e Qz5 Qz3 Qz6a4 Qzd6e Qzd60 Qz54 Qz1 Qzc08 Qz6a5.
Import Qz10f0 Qz10e9.
Import Qz118f Qz118b Qz8f2.
Theorem catalog_withdrawal_address_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) spec dest key value ret:
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->record_key_size spec=20 ->
gas_cell s (if block then bs else tx)(record_offset spec)=Word dest ->
96<=w2n key ->w2n key+20<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder Group Catalog Cell Buf Code In Width Field Low High M Tab K V Run.
pose proof Group as(hp & old & fresh & _ & _ & _ & BsEnd & TxEnd & _).
refine(withdrawal_catalog_record_set s t bs pl rows n bo arr tx log buf cell directory floor block spec dest key value ret Group Catalog Cell Buf Code
In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia) _ Run).
intros h xs ys B Y Gr a Q;rewrite Width in Q.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia) a Q)
as(b & len & R & C);exists b,len;auto.
Qed.

Corollary catalog_withdrawal_three_address_set {F}(s t:state 64 F)pl rows n bo arr idx w buf cell directory floor dest key value ret:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
withdrawal_tables s bo arr idx w ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->
mapped s ->has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder (hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & Block) & (_ & Read) & (_ & Write) & Rest) Group Catalog Cell Buf Code Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(catalog_withdrawal_address_set s t bs pl rows n bo arr tx log buf cell directory floor true account_index_table _ key value ret Group Catalog Cell Buf Code
ltac:(apply in_or_app;right;left;reflexivity) eq_refl Block Lo ltac:(lia) M T K V Run).
- exact(catalog_withdrawal_address_set s t bs pl rows n bo arr tx log buf cell directory floor false (Build_record_table 8 20 24 32) _ key value ret Group Catalog Cell Buf Code
ltac:(left;reflexivity) eq_refl Read Lo ltac:(lia) M T K V Run).
- exact(catalog_withdrawal_address_set s t bs pl rows n bo arr tx log buf cell directory floor false (Build_record_table 16 20 24 32) _ key value ret Group Catalog Cell Buf Code
ltac:(right;left;reflexivity) eq_refl Write Lo ltac:(lia) M T K V Run).
Qed.
End Qz1f64.

Module Qz1f65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qz1038 Qz1f5a Qzdd7 Qzdd6 Qz8f.
Import Qzd64 Qz1192 Qz1f5d.
Import Qz1f5f Qz1f60 Qz107e Qz10e9.
Import Qz118b Qz1f63 Qz1f64 Qz8f2 Qz8b7.
Theorem withdrawal_jset_catalog {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->w2n log+journal_bytes<=floor ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M State Group Catalog Cell Buf Code Floor Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & count & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(active_withdrawal_journal_frame s en pl rows n bo arr idx w builder hp next Group State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(withdrawal_catalog_across_journal s en pl rows n bo arr idx w hp next buf cell directory floor
M Group State Catalog H Hn Span D B Write Name Accounts Floor)as Current.
apply(withdrawal_scan_catalog_frame fin t bs pl rows n bo arr tx log buf cell directory floor Frame).
exact(catalog_withdrawal_three_address_set en fin pl rows n bo arr idx w buf cell directory floor dest key val rv
In Entry Current Cell Buf Code Dest Lo Bound (path_mapped _ _ _ _ M Site)Te Ke Ve Call).
Qed.

Lemma withdraw_write_catalog_return {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n buf cell directory floor:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in
mapped s ->withdrawal_tables s bo arr idx w ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->w2n log+journal_bytes<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n bs ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M W Pass Catalog Cell Buf Code Floor Lo End K V Run.
pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Pass).
assert(Cat:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor).
{ exact(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor eq_refl Catalog). }
apply(withdrawal_scan_catalog_frame z (set_locals (locals s) z) bs pl rows n bo arr tx log buf cell directory floor eq_refl).
destruct f;first[exact(catalog_withdrawal_three_address_set en z pl rows n bo arr idx w buf cell directory floor _ addr val rv
S PassEn Cat Cell Buf Code D Lo End M eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_catalog en z bo arr idx w _ addr val rv pl rows n buf cell directory floor
M S PassEn Cat Cell Buf Code Floor D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qz1f65.

Module Qz1f66.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qz1038 Qz1f5b Qz1f5a.
Import Qz1f5c.
Import Qz1f5e Qz1192 Qzd64.
Import Qz1f61.
Import Qz1f65 Qz1f63 Qz118b Qz1f62 Qz8f2 Qz8b7.

Definition withdrawal_complete_catalog {F}(s:state 64 F)bo arr idx w pl rows n buf cell directory floor:=
withdrawal_complete_tables_layout (IndexedLayout pl rows n buf)s bo arr idx w /\
withdrawal_scan_catalog s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.

Section CatalogCommit.
Context (bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(block_key_address(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+journal_bytes<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor.

Lemma catalog_commit_at_frame {F}(s t:state 64 F):state_frame t=state_frame s ->catalog_complete s ->catalog_complete t.
Proof.
intros Frame (Tables & Catalog);split.
- exact(complete_tables_at_frame_layout (IndexedLayout pl rows n buf)s t bo arr idx w Frame Tables).
- exact(withdrawal_scan_catalog_frame s t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor Frame Catalog).
Qed.

Lemma catalog_commit_same_data {F}(s t:state 64 F):
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_complete s ->catalog_complete t.
Proof.
intros M Mem G D B (Tables & Catalog);split.
- exact(complete_tables_same_layout (IndexedLayout pl rows n buf)bo arr idx w s t Mem G D B Tables).
- pose proof(proj1 Tables)as(hp & a & d & e & H & _ & High & _).
refine(withdrawal_catalog_across_journal s t pl rows n bo arr idx w hp hp buf cell directory floor
M (proj1(proj2 Tables)) (proj1 Tables) Catalog H
ltac:(unfold heap_ptr_at;rewrite G;exact H) ltac:(lia) D B _ ltac:(now rewrite G) ltac:(now rewrite G) JournalFloor).
unfold journal_older_frame;intros x _ _;exact(f_equal(fun data=>data x)Mem).
Qed.

Lemma catalog_commit_write {F}(s t:state 64 F)f key v addr val:
mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
catalog_complete t.
Proof.
intros M (Tables & Catalog) Lo Hi K V Run;split.
- exact(write_complete_return_layout (IndexedLayout pl rows n buf)s t bo arr idx w f key v addr val M Tables Lo Hi K V Run).
- exact(withdraw_write_catalog_return s t bo arr idx w f key v addr val pl rows n buf cell directory floor
M (proj1 Tables)(proj1(proj2 Tables)) Catalog CellFit BufFit CodeFit JournalFloor Lo Hi K V Run).
Qed.

Lemma catalog_set_account {F}(s t:state 64 F) addr val ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(catalog_commit_at_frame u t (direct_return_frame _ _ _ _ End));exact(catalog_commit_write s u TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma catalog_set_account_call {F}(s t:state 64 F) addr val e1 e2:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(catalog_commit_at_frame fin t Exit(catalog_set_account en fin addr val rv Me(catalog_commit_at_frame s en Entry W)Lo Hi K Va E)).
Qed.
Lemma catalog_empty_storage {F}(s t:state 64 F) ret:mapped s ->catalog_complete s ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ (proj1(proj1 S)))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(catalog_commit_same_data s t M Mem Gl D B S).
Qed.
Lemma catalog_destroy_account {F}(s t:state 64 F) addr ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(catalog_commit_at_frame fin u Exit(catalog_empty_storage en fin v Me(catalog_commit_at_frame s en Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(catalog_commit_at_frame z t (direct_return_frame _ _ _ _ End));exact(catalog_set_account_call u z addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem catalog_modify_state_commit {F}(s t:state 64 F) addr val ret:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(catalog_set_account_call s u addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:catalog_complete b)by(exact(catalog_commit_same_data u b Mu Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
eapply(catalog_commit_at_frame z);[exact(direct_return_frame _ _ _ _ End)|].
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(catalog_commit_at_frame fin z Exit(catalog_destroy_account en fin addr v0 Me(catalog_commit_at_frame b en Entry Up)Lo Hi Addr E)).
Qed.

End CatalogCommit.
End Qz1f66.

Module Qz1f67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzab5 Qz4f8.
Import Qz1193 Qz10e9 Qz1f60 Qz107e.
Example empty_keeps_index: forallb(Qz17c.entry_ok (builder_index_name false) empty_account_family)(functions guestAst)=true /\keeps_key (builder_index_name false) empty_account_family empty_sender_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1192 Qzd64.
Theorem withdrawal_empty_indexed {F}(start s t:state 64 F)bo arr idx w pl rows n builder buf:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->active_builder_index s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->evaluate(empty_sender_call,s)=(None,t) ->active_builder_index t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M Base Site St Group Index Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_retains_account_index s t pl rows n bo arr idx w builder hp next buf Group St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
- exact(run_keeps_key _ _ (proj1 empty_keeps_index) (empty_sender_call,s)(proj1 Ms)(proj2 empty_keeps_index) _ _ Run).
Qed.
End Qz1f67.

Module Qz1f68.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz17c.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz23.
Local Opaque guestAst guest_table.
Import Qz1038.
Theorem withdrawal_witness_passive input ctxt s0 k en last bo arr idx w nib lower rv suffix stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->passive_withdrawal_state en w bo arr suffix stop ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->passive_withdrawal_state last w bo arr suffix stop.
Proof.
intros D start At St (Slo & BaseLow & Room & Rows & h & aa & dd & ee & P0 & Top & Group) Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
unfold heap_ptr_at in P0;rewrite Hp in P0;injection P0 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(FitTx:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Slo|split;[exact BaseLow|split;[exact Room|split]]].
- apply(passive_rows_frame en last w suffix stop Rows FitTx Dom);intros b n cell [(-> & ->)|(-> & ->)] [L Hx];apply Old;lia.
- exists next,aa,dd,ee;split;[exact H|split;[lia|]].
apply(group_data_frame en last hp next _ _ Group (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Group row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End Qz1f68.

Module Qz1f69.
Import Qz1181 Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzdda Qz1099 Qz1c3 Qz23.
Local Opaque guestAst guest_table.
Import Qz1f62 Qz1f68.
Import Qz1f5c.
Import Qzde2.
Section Lift.
Variable layout : withdrawal_layout_kind.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout) s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply((complete_tables_at_frame_layout layout) u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact((write_complete_return_layout layout) s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->(withdrawal_complete_tables_layout layout) s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout layout) en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout layout) last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof((write_complete_return_layout layout) s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact((complete_tables_at_frame_layout layout) u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout layout) m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm ((complete_tables_at_frame_layout layout) u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact((complete_tables_at_frame_layout layout) z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me ((complete_tables_at_frame_layout layout) z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout layout) last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout layout) f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof (proj1 W) as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
split;[exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W) Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n sponge_frontier<=w2n(w_bs w))by(destruct (proj1 W) as(h & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floor & _);exact Floor).
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(withdrawal_witness_passive input ctxt s0 k en last bo arr idx w nib lower v suffix stop D (reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W) Order Nib Above U P End ltac:(lia))| |].
- apply(withdrawal_group_witness_return input ctxt s0 k en last lower (w_bs w) pl rows n bo arr (w_ts w)(w_log w)builder nib v D (reached_trans _ _ _ _ _ _ Out Visit) Nib Above U P (proj2 W));[exact Floor'|exact End|lia].
- split.
+ apply(withdrawal_group_witness_return input ctxt s0 k en last lower (w_bs w) pl rows n bo arr (w_ts w)(w_log w)(BuilderKeyBuffer buf) nib v D (reached_trans _ _ _ _ _ _ Out Visit) Nib Above U P (proj1(proj2 W)));[exact Floor'|exact End|lia].
+ apply(withdrawal_index_witness_return input ctxt s0 k en last lower (w_bs w) pl rows n bo arr (w_ts w)(w_log w)(BuilderKeyBuffer buf) nib v buf D (reached_trans _ _ _ _ _ _ Out Visit) Nib Above U P (proj1(proj2 W))(proj2(proj2 W)));[exact Floor'|exact End|lia].
Qed.
End Lift.
End Qz1f69.

Module Qz1f6a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzab5 Qz4f8.
Import Qz1038 Qz1f5a.
Theorem withdrawal_empty_passive {F}(start s t:state 64 F)bo arr idx w suffix stop:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->passive_withdrawal_state s w bo arr suffix stop ->evaluate(empty_sender_call,s)=(None,t) ->passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(journal_passive_rows s t w bo arr idx suffix stop hp next St Pass Hp Pt Size Dom Byte).
intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz1f6a.

Module Qz1f6b.
Import Qz1f67 Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzdda Qz1099 Qz1c3 Qz23.
Local Opaque guestAst guest_table.
Import Qz1f69 Qz109b Qzab5 Qzbfc.
Import Qz1f6a Qz1f62.
Import Qz1f5c.
Import Qz1193.
Section Complete.
Variable layout : withdrawal_layout_kind.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:(withdrawal_complete_tables_layout layout) z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout layout) input ctxt s0 k out en z bo arr idx w addr lower v D Out Here ((complete_tables_at_frame_layout layout) s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout layout) z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply((complete_tables_at_frame_layout layout) mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B) Call)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(withdrawal_empty_passive start b mid bo arr idx w suffix stop M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B) Call)|exact(withdrawal_empty_active start b mid bo arr idx w pl rows n builder M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B) Call)|split;[exact(withdrawal_empty_active start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B)) Call)|exact(withdrawal_empty_indexed start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) buf M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))(proj2(proj2 B)) Call)]].
Qed.
End Complete.
End Qz1f6b.

Module Qz1f6c.
Import Qz1f60 Qz8b7 Qz107e.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Section Complete.
Variable layout : withdrawal_layout_kind.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_complete_tables_layout layout s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
(match layout with IndexedLayout _ _ _ _=>FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false)|_=>True end) ->
withdrawal_complete_tables_layout layout t bo arr idx w.
Proof.
intros (St & Pass) H N A Span Gl D B W Name;split;[exact(tables_across_journal_frame s t bo arr idx w hp next St H N A Span Gl D B W)|
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(journal_passive_rows s t w bo arr idx suffix stop hp next St Pass H N(proj1 Span) D B W)|exact(active_withdrawal_journal_frame s t pl rows n bo arr idx w builder hp next Pass St H N A Span Gl D B W)|split;[exact(active_withdrawal_journal_frame s t pl rows n bo arr idx w (BuilderKeyBuffer buf) hp next (proj1 Pass) St H N A Span Gl D B W)|exact(journal_retains_account_index s t pl rows n bo arr idx w (BuilderKeyBuffer buf) hp next buf (proj1 Pass) St H N A Span Gl D B W Name (proj2 Pass))]]].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out credit_body s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:(withdrawal_complete_tables_layout layout) z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout) input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout layout) z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:(withdrawal_complete_tables_layout layout) mid bo arr idx w).
{ destruct Fm as(G & Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- destruct layout;try exact Logic.I;rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout layout) f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout layout) en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout layout) mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End Qz1f6c.

Module Qz1f6d.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import Ast.
Import Parameters.
Import Qz3 Qz5 Qz41 Qz4a Qzdd8.
Open Scope N_scope.
Definition withdrawal_row_address rows j:=(indexed_word rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input (rows bs:word 64) j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,indexed_word;rewrite frame_slot_offset by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=withdraw_call(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Definition withdrawal_iteration:=match function_body guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
End Qz1f6d.

Module Qz1f6e.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f6c Qz1f6d Qz10a7 Qz41 Qz337 Qz1c Qz26 Qze0 Qz82b Qz5f3.
Import Qze3.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Variable layout : withdrawal_layout_kind.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change((withdrawal_complete_tables_layout layout) z bo arr idx w);exact((output_withdrawal_credit_complete_layout layout) input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout layout) s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w:
(withdrawal_complete_tables_layout layout) s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 S)as(hp & a & d & e & H & Al & Hi & _).
apply((complete_tables_across_journal_layout layout) s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
- destruct layout;try exact Logic.I;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout) en bo arr idx w)by(exact((complete_tables_same_layout layout) bo arr idx w b en Mem G Dom Byte ((complete_tables_at_frame_layout layout) s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout layout) last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout layout) after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout layout) s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout) t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D Out Here ((complete_tables_at_frame_layout layout) s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time).
Qed.
End CompleteRows.







Definition withdrawal_loop_complete (suffix stop:word 64) := @withdrawal_loop_complete_layout (PassiveLayout suffix stop).
End Qz1f6e.

Module Qz1f6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzdda Qz1098 Qz1099 Qz1c3 Qz23.
Local Opaque guestAst guest_table.
Import Qz109a Qz109b Qzab5 Qzbfc.
Import Qzdd0 Qz95a Qz156 Qz150 Qz40 Qz1c6 Qz16a Qz86 Qzfd Qz679.

Import Qz1c6 Qz156 Qz4f.
Import Qz109e Qz906 Qzbfc Qz54 Qz4f5 Qzdd1 Qzd50 Qz109c Qz10a1 Qz67 Qz81 Qz3b8 Qzd1f.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz10a2 Qz10a3 Qz10a5 Qz51.
Import Qz890 Qz10a6 Qz41 Qz82b Qz8c Qze0.
Import alist.
Import Qz10a7 Qz10a8 Qz337 Qz1c Qz26.
Import Qz10a9 Qz5f3.
Import Qzab6.
Import Qz10b9.
Theorem withdrawal_loop_earlier_word input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->w2n nib+64<=w2n cell ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Before Journal Below.
exact(withdrawal_loop_earlier_word_observed input ctxt s0 k out bo arr idx w rows n lower cell nib D Out Order Lo Size Cap U P Front (or_introl(conj Before Journal)) Below).
Qed.
End Qz1f6f.

Module Qz1f70.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd6d Qzc01 Qzd57 Qzd52 Qzd4f Qzcd0 Qz6a5 Qz8c5 Qz8cb Qzc09 Qz6a6 Qzbfe Qz184 Qzd4 Qzc06 Qzc08 Qze96 Qze97 Qz1035 Qz4f Qz378 Qz44f.
Open Scope N_scope.
Import Qz1036 Qzd6e Qz8c7 Qz1e Qz18 Qz5 Qz81 Qz5d5 Qzce1 Qzd6c Qz159 Qz31b Qzce0 Qz6ac.
Import Qz1038 Qz1037 Qz6ad Qzd54 Qz17c Qzd6f ProtectedGlobal Qz1 Qze1.
Theorem fresh_passive_withdrawal_state {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists w suffix stop,withdrawal_tables t bo arr idx w /\passive_withdrawal_state t w bo arr suffix stop.
Proof.
intros M B At U P Cut Run S;destruct(fresh_withdrawal_tables start s t lower bo arr idx M B At U P Cut Run S)as(w & State).
destruct(initialized_withdrawal_suffix start s t lower bo arr idx M B At U P Cut Run S)
as(stop & buf & log & bs & bt & ts & Sk0 & J0 & Bs & Bt & Ts & Hp & rd & wr & storage & a & d & e & Rd & Wr & St & Lr & Lw & Ls & End & suffix & Low & High & Rows & Group).
exists w,suffix,stop;split;[exact State|].
destruct State as(old & aa & dd & ee & H & Al & Fit & Sk & J & Cap & Bs' & Ts' & _ & _ & _ & _ & _ & Floor & Gap & Gap2 & _ & _ & _ & _ & _ & Bt' & Rd' & Wr' & St' & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Skeep:FLOOKUP(globals t)sk_key=FLOOKUP(globals s)sk_key).
{ pose proof initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _).
exact(run_keeps_key _ _ Closed (_,s) C (eq_refl:keeps_key sk_key after_init_name Qz8c7.fresh_tx_call=true) _ _ Run). }
destruct journal_globals_fixed as[(_ & Fixed) _].
pose proof(run_keeps_key _ _ Fixed (_,s) C (eq_refl:keeps_key(strlit "journal")after_init_name Qz8c7.fresh_tx_call=true) _ _ Run)as Jkeep.
change(FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))in Jkeep.
rewrite Skeep,Sk0 in Sk;injection Sk as EQ;subst buf;rewrite Jkeep,J0 in J;injection J as EQ;subst log.
rewrite Bs' in Bs;injection Bs as EQ;subst bs;rewrite Ts' in Ts;injection Ts as EQ;subst ts.
destruct Bt as(_ & BT);rewrite(proj2 Bt')in BT;injection BT as EQ;subst bt.
destruct Rd as(_ & RD);rewrite(proj2 Rd')in RD;injection RD as EQ;subst rd.
destruct Wr as(_ & WR);rewrite(proj2 Wr')in WR;injection WR as EQ;subst wr.
destruct St as(_ & ST);rewrite(proj2 St')in ST;injection ST as EQ;subst storage.
change(w2n sponge_frontier)with 2701132496 in Floor.
split;[lia|split;[lia|split;[lia|split;[exact Rows|exists stop,a,d,e;split;[exact Hp|split;[lia|exact Group]]]]]].
Qed.
End Qz1f70.

Module Qz1f71.
Import Qz1181 Qz8b7 Qzd64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzdda Qz1099 Qz1c3 Qz23.
Local Opaque guestAst guest_table.
Import Qz1f62 Qz1f68.
Import Qz1f5c.
Import Qzde2.

Import Qz1f66 Qz117f Qz1182 Qz1180 Qz114a Qz118b Qz111f Qz8b7 Qz1159 Qz8f2.
Section CatalogReads.
Context (bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(block_key_address(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+journal_bytes<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor.
Local Abbreviation AtFrame := (catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor).
Local Abbreviation Write := (catalog_commit_write bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor).

Lemma catalog_record_account_read {F}(s t:state 64 F) addr rv:mapped s ->catalog_complete s ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(AtFrame u t (direct_return_frame _ _ _ _ End));exact(Write s u BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem catalog_optional_account {F}(s t:state 64 F) addr rv:
mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_complete en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_complete last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(Write s u TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(Write m z TransactionRead keyexp one addr(n2w 1) Mm (AtFrame u m Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(catalog_record_account_read en f addr r Me (AtFrame z en Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.

Theorem output_withdrawal_optional_catalog input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo -> w2n(w_bs w)<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site St Order CatalogFloor Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(catalog_optional_account s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here (Tables & Catalog) End Ct;pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(bs & nib & B & Nib & Above).
pose proof(proj1 Tables)as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
assert(Front:w2n sponge_frontier<=w2n(w_bs w)).
{ destruct(proj1 Tables)as(h & aa & dd & ee & H0 & A0 & Max & K0 & J0 & Cap0 & B0 & T0 &
Low & KeyEnd & LogEnd & OutEnd & TxEnd & StartFloor & _);exact StartFloor. }
assert(Group:active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf))by(exact(proj1(proj2 Tables))).
assert(Ct':lower<=clock last)by(lia).
split.
- split.
+ exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D Visit (proj1 Tables) Order Nib Above U P End Ct').
+ split.
* exact(withdrawal_group_witness_return input ctxt s0 k en last lower (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v D Visit Nib Above U P Group Front End Ct').
* exact(withdrawal_index_witness_return input ctxt s0 k en last lower (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v buf D Visit Nib Above U P Group (proj2(proj2 Tables)) Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End CatalogReads.
End Qz1f71.

Module Qz1f72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Import Qzab5 Qz4f8 Qz109b.
Import Qz1193 Qz10e9 Qz1f60 Qz107e.
Example empty_keeps_index: forallb(Qz17c.entry_ok (builder_index_name false) empty_account_family)(functions guestAst)=true /\keeps_key (builder_index_name false) empty_account_family empty_sender_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1192 Qzd64.

Import Qz1f63 Qz118b Qz8b7 Qz1f71 Qz1f66 Qz1f67 Qz8f2 Qz1c3 Qz23 Qzbfc.
Example empty_keeps_catalog:
forallb(Qz17c.entry_ok (strlit "bal_accounts") empty_account_family)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") empty_account_family empty_sender_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem withdrawal_empty_catalog {F}(start s t:state 64 F)bo arr idx w pl rows n buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->withdrawal_scan_catalog s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n(w_log w)+journal_bytes<=floor ->evaluate(empty_sender_call,s)=(None,t) ->
withdrawal_scan_catalog t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Proof.
intros builder M Base Site St Group Catalog FloorBound Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(withdrawal_catalog_across_journal s t pl rows n bo arr idx w hp next buf cell directory floor
Ms Group St Catalog Hp Pt (conj Size Bound) Dom Byte _ _ _ FloorBound).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
- exact(run_keeps_key _ _ (proj1 empty_keeps_index) (empty_sender_call,s)(proj1 Ms)(proj2 empty_keeps_index) _ _ Run).
- exact(run_keeps_key _ _ (proj1 empty_keeps_catalog) (empty_sender_call,s)(proj1 Ms)(proj2 empty_keeps_catalog) _ _ Run).
Qed.

Theorem output_withdrawal_account_catalog input ctxt s0 k out s t bo arr idx w addr lower rv
pl rows n buf cell directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->
w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(block_key_address(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+journal_bytes<=floor ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_complete_catalog t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site W Order Floor CellFit BufFit CodeFit JournalFloor Lo Hi A U P Run Time.
pose proof (evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D) as C.
pose proof (declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D) as Dom.
assert(M:mapped start).
{ unfold mapped;split;[exact C|exact Dom]. }
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_complete_catalog z bo arr idx w pl rows n buf cell directory floor).
{ apply(output_withdrawal_optional_catalog bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
input ctxt s0 k out en z addr lower v D Out Here (catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor s en eq_refl W)
Order Floor Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as FromStart.
split.
- split;[exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D) FromStart (proj1(proj1 B)) Call)|].
split.
+ exact(withdrawal_empty_active start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) M (declaration_base _ _ _ D)
FromStart (proj1(proj1 B))(proj1(proj2(proj1 B))) Call).
+ exact(withdrawal_empty_indexed start b mid bo arr idx w pl rows n (BuilderKeyBuffer buf) buf M (declaration_base _ _ _ D)
FromStart (proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2(proj2(proj1 B))) Call).
- exact(withdrawal_empty_catalog start b mid bo arr idx w pl rows n buf cell directory floor M (declaration_base _ _ _ D) FromStart
(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2 B)JournalFloor Call).
Qed.
End Qz1f72.

Module Qz1f73.
Import Qz1f60 Qz8b7 Qz107e.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f66 Qz1f72 Qz1f63 Qz8f2 Qzd52 Qz1f6c.
Theorem output_withdrawal_credit_catalog input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_complete_catalog s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->
w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(block_key_address(w_bs w))+52<=w2n(w_ts w) ->
w2n(w_log w)+journal_bytes<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_complete_catalog t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site Input Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey Akey U P Run Cut.
set(Complete:=fun x:state 64 HostMemory.HostMemory=>withdrawal_complete_catalog x bo arr idx w pl rows n buf cell directory floor)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

lazymatch type of Look with evaluate(_,?st0)=_=>set(account_entry:=st0)in * end.
assert(Zs:Complete z).
{ apply(output_withdrawal_account_catalog input ctxt s0 k out account_entry z bo arr idx w addr lower ret pl rows n buf cell directory floor D Out Enter
(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor s account_entry eq_refl Input)
Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor z b eq_refl Zs)as State.
pose proof(proj1(proj1 State))as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached output_init out after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached output_init out commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:Complete mid).
{ destruct Fm as(G & Old).
assert(Ptr:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Align:aligned 3(heap_next hp(n2w 56)))by(unfold heap_next;apply aligned_align).
assert(Span:w2n hp<=w2n(heap_next hp(n2w 56))<=w2n heap_limit)by(lia).
assert(Gl:withdrawal_global_frame b mid).
{ intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity]. }
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Framed:journal_older_frame b mid hp(w_log w))by(intros x Before _;exact(Old x Before)).
assert(Key:FLOOKUP(globals mid)(builder_index_name false)=FLOOKUP(globals b)(builder_index_name false))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals b)(strlit "bal_accounts"))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
split.
- exact(complete_tables_across_journal_layout (IndexedLayout pl rows n buf) b mid bo arr idx w hp(heap_next hp(n2w 56))
(proj1 State) H Ptr Align Span Gl Dom Byte Framed Key).
- exact(withdrawal_catalog_across_journal b mid pl rows n bo arr idx w hp(heap_next hp(n2w 56))
buf cell directory floor Mb (proj1(proj2(proj1 State))) (proj1(proj1 State))(proj2 State)H Ptr Span Dom Byte Framed Key Accounts JournalFloor). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(after_commit & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid after_commit (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact(catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor f t
(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))
(catalog_modify_state_commit bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor
en f addr hp v Me (catalog_commit_at_frame bo arr idx w pl rows n buf cell directory floor mid en Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Qz1f73.

Module Qz1f74.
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
Import Qz109e Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics Parameters.
Import Qz10a4 Qz1f6b Qz1f62 Qz1f5c Qz1f5a Qz1192 Qzdce Qzd6f Qzd6e Qz5d5 Qz1e Qze1 Qz1c3 Qz23 Qz8f Qzdd6 Qzd4 Qz4a Qz8c Qzdcd Qzdd8 Qzdd7 Qz51 Qz906.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz1f6c Qz1f6d Qz10a7 Qz41 Qz337 Qz1c Qz26 Qze0 Qz82b Qz5f3.
Import Qze3 Qzd52.
Local Lemma credit_call_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.

Import Qz1f66 Qz1f73 Qz1f63 Qz118b Qz1f6e Qz8f2 Qz8b7 Qz107e.
Section CatalogCreditRows.
Context (bo arr idx:word64)(w:withdrawal_addresses)(pl input_rows row_count buf cell directory:word64)(floor:N).
Hypothesis BlockFloor:w2n(w_bs w)<=floor.
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(block_key_address(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+journal_bytes<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=
withdrawal_complete_catalog s bo arr idx w pl input_rows row_count buf cell directory floor.
Local Abbreviation AtFrame := (catalog_commit_at_frame bo arr idx w pl input_rows row_count buf cell directory floor).
Theorem actual_catalog_row_credit input ctxt s0 k out s t rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & L & Body & _ & ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(increment_eval s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Path:reached output_init out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
apply(AtFrame z (set_locals (locals s) z) eq_refl).
exact(output_withdrawal_credit_catalog input ctxt s0 k out en z bo arr idx w addr lower v pl input_rows row_count buf cell directory floor
D Out Path (AtFrame s en eq_refl State) Order BlockFloor CellFit BufFit CodeFit JournalFloor Begin End eq_refl U P Body Time).
Qed.

Lemma withdraw_reset_catalog {F}(s t:state 64 F):
mapped s ->catalog_complete s ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->catalog_complete t.
Proof.
intros M (Tables & Catalog) Run;split.
- exact(withdraw_reset_complete_layout (IndexedLayout pl input_rows row_count buf)s t bo arr idx w Tables Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof(proj1 Tables)as(hp & a & d & e & H & Al & Hi & _).
refine(withdrawal_catalog_across_journal s (set_global(strlit "journal_n")(ValWord(n2w 0))s) pl input_rows row_count bo arr idx w hp hp buf cell directory floor
M (proj1(proj2 Tables))(proj1 Tables) Catalog H _ ltac:(lia) eq_refl eq_refl _ _ _ JournalFloor).
+ unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
+ intros x Old Outside;reflexivity.
+ cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
+ cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_catalog input ctxt s0 k out s t rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site Run)as(raw & u & V & A1 & B1 & ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(indexed_eval s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ A1 B1)as(amt & z & _ & A2 & B2 & ->).
lazymatch type of B2 with evaluate(_,?entry_state)=_=>set(b:=entry_state)in * end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out A2))).
destruct(normal_arithmetic_bind _ _ _ _ _ _ (strlit "u256_mul") _ _ (proj1 Mb) ltac:(vm_compute;reflexivity) A2 B2)
as(v & en & last & A3 & L & B3 & Mem & G & Dom & Byte & Exit & Clock).
destruct(seq_done _ _ _ _ B3)as(mid & Credit & Rest).
assert(R:has_word en(strlit "w")(indexed_word rows(n2w j)44)).
{ unfold has_word;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:catalog_complete en)by(exact(catalog_commit_same_data bo arr idx w pl input_rows row_count buf cell directory floor CellFit BufFit CodeFit JournalFloor
b en Mb Mem G Dom Byte (AtFrame s b eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_catalog_row_credit input ctxt s0 k out en mid rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(mapped_preserved _ _ _ _ Credit (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out At)))as Mm.
pose proof(withdraw_reset_catalog mid after Mm Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
eapply AtFrame;[exact Exit|exact(AtFrame after last F Cl)].
Qed.
Theorem withdrawal_loop_catalog input ctxt s0 k out rows n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
catalog_complete s ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_catalog input ctxt s0 k out (dec_clock s) mid rows j n lower D Out Here (AtFrame s (dec_clock s) eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time).
Qed.

End CatalogCreditRows.
End Qz1f74.

Module Qz1f75.
Import Qz150.
Import Qz8f2.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz6ac.
Import Parameters.
Import Qz6ad Qz876 Qz1e Qz8f Qz18 Qz7.
Import Qze3 Qz32a Qz890.
Import SourceSemantics.
Import Qz2ac Qz23.
Import lemmas.
Import Qz450 Qzd4.
Import Qz1c6.
Import Qzcca.
Import alignment.
Import Qz906.
Import extra.
Import option.
Import Qz1393 Qz8b7.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qz8c7.
Import Qzce0.
Import Qz176d.
Import Qzd54.
Import Qz10e9.
Import Qzd1d.
Import Qz1157.
Import Qzd6e.
Import Qzdd8.
Import Qz5f3.

Import Qz10a9.
Import Qz10aa.
Import Qz10bb.
Import Qz1f70.

Import Qz13a2.
Import Qz1255 Qz160f.
Import Qz140d Qz140c Qz1f66 Qz1f74.
Import Qz138b Qz876 Qz6ad Qz10d7 Qz1051.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

(* Framing back: the withdrawal loop/merge invariant gives prior_withdrawal_catalog, given the sk key address,
   the payload words and the key-buffer placement. *)



Example withdrawal_key_checks:before_cut tail_marker system_packet_site safe_before_init withdrawal_stmt=false /\
keeps_key sk_key after_init_name withdrawal_stmt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* A reached, normally completing process_withdrawals call keeps prior_withdrawal_catalog, given the payload
   words at the merge and preservation of the loop invariant across incorporate_tx_into_block. *)



(* The WD premise of FirstRequestWalk, in its exact shape, from per-call payload/merge obligations and the pl local. *)
End Qz1f75.

Module Qz1f76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1437 Qz1039 Qz1033 Qz1032.
Import Qz1441 Qz143f Qz118b Qz116d Qz1136 Qz111f Qz114e Qz1157 Qz8b7 Qz1c6.
Theorem catalog_direct_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz1e.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
destruct(indexed_catalog_group_union initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M (reached_child _ _ _ _ _ _ At Edge) Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Lemma catalog_union_preserves_empty_outer {F}(initial s t:state 64 F)
bs pl rows n bo arr tx log builder (cell:word 64) off:
mapped initial ->reached Qz1e.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
withdrawal_empty_outer s ->withdrawal_empty_outer t.
Proof.
intros M At In G Front Prior Run (ts & storage & Ts & Slot & Zero).
pose proof G as(h & os & fs & _ & _ & _ & _ & _ & _ & Tx & _).
assert(Eq:ts=tx).
{ change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Ts in Tx;now injection Tx. }
subst ts.
destruct(active_withdrawal_one_union initial s t bs pl rows n bo arr tx log builder cell storage off M
At In G Front Prior Slot Zero Run)as(Next & Ptr & Count & _).
pose proof Next as(h' & os' & fs' & _ & _ & _ & _ & _ & _ & Tnext & _).
exists tx,storage;exact(conj Tnext(conj Ptr Count)).
Qed.

Theorem catalog_direct_merge_prefix_with_empty_outer {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz1e.entry_call initial merge_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(merge_body,s)=(Some(panSem.Return rv),t) ->
exists mid,reached merge_body s outer_stage mid /\
evaluate(outer_stage,mid)=(Some(panSem.Return rv),t) /\
active_block_transaction_tables mid bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(withdrawal_empty_outer s ->withdrawal_empty_outer mid).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached merge_body s merge_body s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:withdrawal_empty_outer s ->withdrawal_empty_outer s)by auto.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached merge_body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(catalog_direct_union initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G C Front Prior Run)as(New & Layout & K);
assert(E:withdrawal_empty_outer s ->withdrawal_empty_outer mid)by(
intro Begin;exact(catalog_union_preserves_empty_outer initial st mid bs pl rows n bo arr tx log builder cell off
M (reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Front Prior Run (Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
clear Word G C K At;rename W into Word,New into G,Layout into C
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached merge_body s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End Qz1f76.

Module Qz1f77.
Import Qz8f2.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz5ff Qz1 Qz628.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5 Qz184.
Import lemmas.
Import Qz450 Qzd4 Qz44f.
Import Qz54.
Import Qzc08.
Import Qz8c5.
Import alignment.
Import Qzd60 Qzd64.
Import extra.
Import option.
Import Qz118b Qz8b7.
Import asm.
Import list.
Import alist.
Import Qz8e9.
Import ffi.
Import Qz176d.
Import Qz6fe.
Import Qz111f Qz1180.
Import Qz10e4 Qzed2.
Import Qz114e Qz1157.
Import Qzd6e.
Import Qz1051.
Import Qz103a.
Import Qz10d6 Qz10d4.
Import Qz10bc Qz1094.
Import Qz10f3 Qz10dd Qz64f Qz10d2 Qz10d1 Qz10d0 Qz1032.
Import Qz115c Qz1179 Qz1185 Qz114c Qz118a Qz1189 Qz1136.


Import Qz118b Qz1f76 Qz1033.
Import Qz629.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* incorporate_tx_into_block at a withdrawal merge keeps the active tables and the scan catalog:
   builder account scan (catalog_account_scan invariant), the five unions (catalog_direct_merge_prefix_with_empty_outer),
   and the empty storage stage (empty_outer_tail_frame). *)
Theorem withdrawal_merge_scan_catalog input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_withdrawals)body ->reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
active_block_transaction_tables en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
pinned_sources en(w_ts w)pins ->
withdrawal_scan_catalog en (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
active_block_transaction_tables fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog fin (w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor /\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in *;set(tx:=w_ts w)in *;set(log:=w_log w)in *;set(builder:=BuilderKeyBuffer buf)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(path_code _ _ (proj1 M) _ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(returning_merge_stages en fin C Merge)as(b & next & tail & z & val & B & Build & B0 & E & E0 & TailRun & Last & Clock).
pose proof(path_code _ _ C _ _ B)as Cb.
destruct(withdrawal_builder_account_stages b next Cb Build)as(first & mid & Here & Entry & Loop & Tail & Exit).

pose proof Group as(hp0 & old & fresh & _ & _ & _ & _ & _ & _ & Ts & Bl & Tx & _ & Gr & _).
destruct(row_binding_member en tx tx_rows fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Row & Slot & Width & _).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:leaf_table_slot b tx 16(table_address item))by(change(leaf_table_slot(state_frame b)tx 16(table_address item));rewrite B0;exact Slot).
assert(Peer:account_write_member en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
destruct(withdrawal_key_at_merge en bo arr idx w W
(initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(KeyId & KeyLow & KeyEnd).
change(w2n bs+80<=w2n(block_key_address bs))in KeyLow.
change(w2n(block_key_address bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128).
{ pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & Log & Out & _).
change(w_buf w=block_key_address bs)in KeyId;rewrite <-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
active_block_transaction_tables y bs pl rows n bo arr tx log builder /\pinned_sources y tx pins /\
account_write_member y bs pl rows n bo arr tx log builder item /\memory y cell=memory en cell /\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(state_frame first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en (state_frame en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en) Catalog). }
assert(Step:normal_frame builder_incorporation_call b Q account_scan_body).
{ intros x out r It Body Good Init.
pose proof Init as(Gx & _ & Px & _ & _).
assert(Aw:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ pose proof(captured_account_write_table b x tx (table_address item) Cb Tb SlotB It)as Saved.
intros aw Loc;unfold has_word in Loc,Saved;rewrite Saved in Loc;injection Loc as <-;exact(proj1 Px). }
pose proof(path_code _ _ Cb _ _ It)as Cx.
refine(checked_normal_frame_control account_scan_body x Q Cx (fun _=>false) account_scan_writer (account_scan_writer_calls _ x Q Cx _) ltac:(intros q X;discriminate X) account_scan_body ltac:(vm_compute;reflexivity) x out r(reached_root _ _) Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run (Gu & Pu & Present & Cell & Current).
unfold listed_builder_call in Check;apply existsb_exists in Check as(name & Inside & Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame (state_frame u) u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u)) Current)
as(h & parts & records & zones & Dir & Snapshot & Iu & HeapFloor & FloorBound & Regions).
pose proof Regions as(BlockOwned & TxOwned & CellOwned & BufOwned & CodeOwned).
pose proof Gu as(h' & _ & _ & Ptr & _ & _ & _ & FitTx & BsU & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
assert(Change:exists top more rs zs,w2n h<=w2n top /\directory_growth h parts records zones more rs zs /\
catalog_directory result top directory more rs zs /\catalog_table_snapshot result top bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables result bs pl rows n bo arr tx log builder /\
separated_builder_index result bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory result a=memory u a) /\retains_account_write u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup (function_body guestFn_get_code).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) Under))as Mu.
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' & Name & Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as <-.
destruct(catalog_indexed_get_code u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly (proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top & more & Grow & Progress & Final & Tables & GroupResult & Ix & Write).
pose proof(indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(separated_builder_index_active u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_ & _ & Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+ lookup_merge_table_body Lookup (function_body guestFn_idx_start_account).
destruct(owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top & more & Grow & Progress & GroupResult & Ix & Final & Tables & Keep & Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+ assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[withdrawal_account_changes map List.In]in *;intuition congruence).
assert(Target:List.In(f,cmd)account_vector_targets).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup (function_body guestFn_add_balance_change)|lookup_merge_table_body Lookup (function_body guestFn_add_nonce_change)|
lookup_merge_table_body Lookup (function_body guestFn_add_code_change)|lookup_merge_table_body Lookup (function_body guestFn_bal_remove_change)];
cbn[account_vector_targets List.In];tauto. }
refine(catalog_indexed_vector_transfer start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M (declaration_base _ _ _ D) ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(account_scan_vector_query start x u f cmd key bs pl rows n bo arr tx log builder (proj1 M)
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ ToMerge B) It) Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:table_address q=table_address item).
{ pose proof(proj1 Px)as SlotI;change(gas_cell x tx 16=Word(table_address item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(account_write_member_in_group x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q (in_or_app _ _ _ (or_intror Member))))as Qready.
pose proof(proj1(proj1 All item (in_or_app _ _ _ (or_intror InI))))as Iready.
pose proof(reusable_address_unique x h0 h0 q item (fresh_instance_is_reusable x h0 q Qready)
(fresh_instance_is_reusable x h0 item Iready) EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top & more & rs & zs & Grow & Progress & Final & Tables & GroupResult & Ix & Keep & Write).
split;[exact GroupResult|split;[exact(pinned_sources_frame u result tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Run)) Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _ (or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result (state_frame result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+ exact(catalog_address_floor_after_growth h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+ split;[lia|].
exact(withdrawal_scan_regions_grow h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia) FitTx ltac:(lia) ltac:(lia) ltac:(lia) Regions). }
pose proof(normal_frame_loop builder_incorporation_call b Q outer_guard account_scan_body Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm & Pins & _ & Value & Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] & Eq & Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32 & Zero).
assert(Empty:withdrawal_empty_outer mid).
{ destruct Gm as(h & xs & ys & _ & _ & _ & _ & _ & _ & T & _);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0 (Exit Empty))as EqTail.
assert(Gt:active_block_transaction_tables tail bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(state_frame mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid))) Sm)as St.
assert(Et:withdrawal_empty_outer tail)by(change(withdrawal_empty_outer(state_frame tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(state_frame tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(catalog_direct_merge_prefix_with_empty_outer start tail z bs pl rows n bo arr tx log buf cell directory floor val
M (reached_trans _ _ _ _ _ _ ToMerge E) Gt St Low Before TailRun)as(m2 & _ & Eval2 & G2 & S2 & K2 & EI).
pose proof(empty_outer_tail_frame m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(active_block_transaction_tables(state_frame fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(state_frame(state_frame fin)=state_frame z);rewrite Last;reflexivity.
- change(memory(state_frame fin)cell=memory en cell);rewrite Last.
change(memory(state_frame z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End Qz1f77.

Module Qz1f78.
Import Qz150.
Import Qz8f2.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz3ab Qz6ac.
Import Parameters.
Import Qz6ad Qz876 Qz1e Qz8f Qz18 Qz7.
Import Qze3 Qz32a Qz890.
Import SourceSemantics.
Import Qz2ac Qz23.
Import lemmas.
Import Qz450 Qzd4.
Import Qz1c6.
Import Qzd1f.
Import Qzd57.
Import Qzcca.
Import alignment.
Import Qz906.
Import extra.
Import option.
Import Qz1393 Qz8b7.
Import Qz13ac.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qz8c7.
Import Qzce0.
Import Qz176d.
Import Qzd54.
Import Qz10e9.
Import Qzd1d.
Import Qz1157.
Import Qzd6e.
Import Qzdd8.
Import Qz1f62.
Import Qz5f3.
Import Qz1f66.
Import Qz10a9.
Import Qz10aa.
Import Qz10bb.
Import Qz1f70.
Import Qz10d7 Qz1051.
Import Qz13a2 Qz1f74.
Import Qz1255 Qz160f.
Import Qz140c.
Import Qz138b.

Import Qz1f75.


Import Qz1f77 Qz1657 Qz10d6 Qz10d4 Qz1f6e Qz103a.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

Definition merge_key_scope k:=if bool_decide(k=strlit "bal_key_buf" \/k=strlit "bo")then after_builder_name else after_init_name.
Example merge_catalog_key_checks:
forallb(fun k=>forallb(Qz17c.entry_ok k(merge_key_scope k))(functions guestAst) &&keeps_key k(merge_key_scope k)withdrawal_merge)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"]=true.
Proof. vm_compute;reflexivity. Qed.

Lemma output_fields_kept {F}(s t:state 64 F)bo arr idx:
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") ->
memaddrs t=memaddrs s ->(forall a,List.In a[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory t a=memory s a) ->
allocated_through(w2n arr+128)(globals t) ->output_fields t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros(B & Gap & _ & Fs) Gb D Mem Al;split;[rewrite Gb;exact B|split;[exact Gap|split;[exact Al|]]].
intros off x In;destruct(Fs off x In)as(Le & Sa & Ga);split;[exact Le|split;[rewrite D;exact Sa|]].
unfold gas_cell in *;rewrite Mem;[exact Ga|].
destruct In as[E|[E|[]]];injection E as <- <-;cbn[List.In];tauto.
Qed.

(* WD with the merge discharged: only the payload words, the two output-field words across the merge,
   the pl local and the later system target remain. *)
End Qz1f78.

Module Qz1f79.
Import Qz150.
Import Qz8f2.
Import Qz5d5 Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1 Qz6ac.
Import Parameters.
Import Qz6ad Qz876 Qz1e Qz8f Qz18 Qz7.
Import Qze3 Qz32a Qz890.
Import SourceSemantics.
Import Qz2ac Qz23.
Import lemmas.
Import Qz450 Qzd4 Qz44f.
Import Qz1c6.
Import Qzd1f.
Import Qzd57.
Import Qzcca.
Import alignment.
Import Qz906.
Import extra.
Import option.
Import Qz1393 Qz8b7.
Import Qz13ac.
Import asm.
Import list.
Import alist.
Import Qz8e9 Qzab6.
Import ffi.
Import Qz8c7.
Import Qzce0.
Import Qz176d.
Import Qzd54.
Import Qz10e9.
Import Qzd1d.
Import Qz1157.
Import Qzd6e.
Import Qzdd8.
Import Qz1f62.
Import Qz5f3.
Import Qz1f66.
Import Qz10a9.
Import Qz10aa.
Import Qz10bb.
Import Qz1f70.
Import Qz10d7 Qz1051.
Import Qz13a2 Qz1f74.
Import Qz1255 Qz160f.
Import Qz140c.
Import Qz138b.

Import Qz1f75.


Import Qz1f77 Qz1657 Qz10d6 Qz10d4 Qz1f6e Qz103a.
Import Qz1f78 Qz1f6f Qzab6 Qz140e.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).

Example merge_bs_check:forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\
keeps_key(strlit "bs")after_init_name withdrawal_merge=true.
Proof. vm_compute;split;reflexivity. Qed.

(* withdrawal_call_catalog_merged with PAY reduced: the payload words come from the call entry through the fresh
   frame and the withdrawal loop (withdrawal_loop_earlier_word); only the four early cells across the merge,
   sponge<=pl and the nibble-buffer order remain. *)
End Qz1f79.

Module Qz1f7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Import Qz116c Qz1157 Qz116f Qz116d Qz1178 Qz1156 Qz114e Qz1136 Qz111f Qz114d Qz1177 Qz1160 Qz1166 Qz116b Qz115e Qz111c Qz111d Qz1030.
Import Qz114c.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qze0 Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac.
Import Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qz67 Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qz5ad.
Import Qz663 Qzc07 Qz662.
Import Qz8c3.
Import Qzd6f.
Import Qzd71.
Import Qzdda Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzc01 Qz9d.
Import Qzdef.
Import Qz1104.
Import Qz1147.
Import Qz116e.
Import Qz1179 Qz116f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* Any catalog-protected region is framed across a directory vector change (add_*_change / bal_remove_change). *)
Lemma catalog_vector_region_frame {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0:
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones b0 len0 ->
aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
framed_directory_entry s(sender_snapshot(contained_word b0 len0)(memory s)).
Proof.
intros Dir Snapshot Prot Align Bound Addr AddrFit Key B Y Group.
pose proof Snapshot as(os & fs & O & Fs & Both & Sep).
destruct(record_groups_agree s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
refine(directory_from_iterator_key s hp directory key segments (catalog_regions records zones) _ bs pl rows n bo arr tx log builder os fs
(catalog_directory_resident s hp directory segments records zones Dir) Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;exact(proj1(catalog_protected_word segments records zones b0 len0 a Prot A)).
- intros a A;exact(proj2(catalog_protected_word segments records zones b0 len0 a Prot A)).
Qed.

Theorem vector_region_kept {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv b0 len0:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones b0 len0 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
forall a,contained_word b0 len0 a ->memory z a=memory u a.
Proof.
intros builder M Base Root Names Look Bsite At Run Group Dir Snapshot Prot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz10bc.withdrawal_account_changes)by(cbn[Qz10bc.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-;pose proof(proj1 Dir)as H.
assert(Bound:96<=w2n hp<=w2n heap_limit).
{ destruct Prot as((p & len & Seg & _) & _).
pose proof(proj1(proj2(proj2(proj2 Dir)))p len Seg)as(Lo & Wide & Top);lia. }
set(frame:=sender_snapshot(contained_word b0 len0)(memory u)).
assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
pose proof(catalog_vector_region_frame u hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0
Dir Snapshot Prot A Bound K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)
by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)
by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
intros a In.
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run a In).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here).
Qed.
End Qz1f7a.

Module Qz1f7b.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a.
Import panLang.
Import Qz8d5 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qz10e9 Qz10ea Qz10ec Qz10f1 Qzdf1.
Import Qz1147 Qz1144 Qz111f Qz1136 Qz10ff Qz1104 Qzbfc.
Import Qz1148 Qz1151 Qz114e.
Import Qz1158 Qz1157 Qz115b.
Import Qz114c Qzd5e Qzd5d.

Import Qz115c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).

(* get_code keeps the block-output words bo..bo+72 (journal_output_regions owned by the block tables). *)
Theorem catalog_indexed_get_code_output {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
w2n buf+52<=w2n bo ->w2n bo+72<=dimword 64 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,contained_word bo 72 a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away BoAfter BoFit Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_builder_index x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,contained_word bo 72 a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier & Out).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(catalog_snapshot_frame_with_write x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia) Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(separated_storage_key_index_frame x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
intros a I;rewrite(f_equal fst Data:memory y=memory x);exact(Out a I).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(separated_storage_key_index_frame s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(catalog_index_code_mark u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu (proj1 Progress) Fit Key Mark).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
split.
2:{ intros a I.
assert(OutReg:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bo 72)
by(left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto).
rewrite(Words _ _ a OutReg I);apply W;right;unfold contained_word in I;lia. }
intros a L E.
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1f7b.

Module Qz1f7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz1437 Qz1039 Qz1033 Qz1032.
Import Qz1441 Qz143f Qz118b Qz116d Qz1136 Qz111f Qz114e Qz1157 Qz8b7 Qz1c6.

Import Qz1f76.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* The five unions keep the block-output words bo..bo+72 (owned regions of the block table group). *)
Theorem catalog_direct_union_out {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz1e.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\memory t cell=memory s cell /\
(forall a,contained_word bo 72 a ->memory t a=memory s a).
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)
as(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
destruct(indexed_catalog_group_union initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val
directory parts records zones M (reached_child _ _ _ _ _ _ At Edge) Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)
as(top & more & Grow & Growth & Final & New & Snap' & Ix' & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- split.
+ change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
+ intros a I;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;apply(Words bo 72);[|exact I].
left;unfold withdrawal_block_regions;right;right;right;left;left;right;left;auto.
Qed.

Theorem catalog_direct_merge_prefix_out {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:
let builder:=BuilderKeyBuffer buf in
mapped initial ->reached Qz1e.entry_call initial merge_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n cell ->w2n cell+8<=w2n bs ->
evaluate(merge_body,s)=(Some(panSem.Return rv),t) ->
exists mid,reached merge_body s outer_stage mid /\
evaluate(outer_stage,mid)=(Some(panSem.Return rv),t) /\
active_block_transaction_tables mid bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor /\memory mid cell=memory s cell /\
(withdrawal_empty_outer s ->withdrawal_empty_outer mid) /\
(forall a,contained_word bo 72 a ->memory mid a=memory s a).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached merge_body s merge_body s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:withdrawal_empty_outer s ->withdrawal_empty_outer s)by auto.
assert(OutW:forall a,contained_word bo 72 a ->memory s a=memory s a)by reflexivity.
do 5(let mid:=fresh "mid" in
lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in
lazymatch h with Seq ?p0 ?q0=>destruct(returning_sequence p0 q0 _ _ _ eq_refl R)as(mid & Run & Rest)end end;
lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>
lazymatch args with context[panLang.Const(n2w ?off)]=>
assert(At:reached merge_body s (union_field_call off) st)by(eapply reached_child;[exact Start|apply seq_left_run]);
destruct(catalog_direct_union_out initial st mid bs pl rows n bo arr tx log buf cell directory floor off M
(reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G C Front Prior Run)as(New & Layout & K & KO);
assert(E:withdrawal_empty_outer s ->withdrawal_empty_outer mid)by(
intro Begin;exact(catalog_union_preserves_empty_outer initial st mid bs pl rows n bo arr tx log builder cell off
M (reached_trans _ _ _ _ _ _ Root At) ltac:(cbn[List.In];tauto) G Front Prior Run (Empty Begin)));
clear Empty;rename E into Empty;
assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));
assert(WO:forall a,contained_word bo 72 a ->memory mid a=memory s a)by(intros a I;exact(eq_trans(KO a I)(OutW a I)));
clear Word G C K KO At OutW;rename W into Word,New into G,Layout into C,WO into OutW
end
end;
lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached merge_body s q mid)
by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;
clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty OutW)))))).
Qed.
End Qz1f7c.

Module Qz1f7d.
Import Qz8f2.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz5ff Qz1 Qz628.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5 Qz184.
Import lemmas.
Import Qz450 Qzd4 Qz44f.
Import Qz54.
Import Qzc08.
Import Qz8c5.
Import Qz670.
Import alignment.
Import Qzd60 Qzd64.
Import extra.
Import option.
Import Qz118b Qz8b7.
Import asm.
Import list.
Import alist.
Import Qz8e9.
Import ffi.
Import Qz176d.
Import Qz6fe.
Import Qz111f Qz1180.

Import Qz10e4 Qzed2.
Import Qz114e Qz1157 Qz1144.
Import Qzd6e.
Import Qz1051.
Import Qz103a.
Import Qz1030.
Import Qz10d6 Qz10d4.
Import Qz10bc Qz1094.
Import Qz10f3 Qz10dd Qz64f Qz10d2 Qz10d1 Qz10d0 Qz1032.
Import Qz1179 Qz1185 Qz114c Qz118a Qz1189 Qz1159 Qz1136.
Import Qz1033.

Import Qz1f7a Qz1f7b Qz1f7c Qz116d.
Import Qz629.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).

(* The scan catalog with its directory segments exposed, plus the protected block-output region on the same segments. *)
Definition scan_out {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_protected_region segments records zones bo 88.
Lemma scan_out_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
scan_out s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp & segments & records & zones & D & S & I & Fl & B & R & _);exists hp,segments,records,zones;exact(conj D(conj S(conj I(conj Fl(conj B R))))). Qed.
Lemma scan_out_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->scan_out s bs pl rows n bo arr tx log buf cell directory floor ->scan_out t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Prot).
exists hp,segments,records,zones;split;[exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir)|].
split;[change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones);rewrite Frame;exact Snap|].
split;[exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix)|].
exact(conj Floor(conj Bound(conj Regions Prot))).
Qed.

(* withdrawal_merge_scan_catalog with the block-output words bo..bo+72 framed across incorporate_tx_into_block,
   given the protected output region in the merge-entry scan catalog and the idx_start_account frame. *)
End Qz1f7d.

Module Qz1f7e.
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
Import option.
Import Qz118b.
Import asm.
Import list.
Import alist.
Import ffi.


Import Qz1f7d Qz15b3 Qz114d Qz116d.
Open Scope N_scope.

(* Any scan catalog yields scan_out: extend its segments with the early region [88,bo+88), which lies below the
   catalog floor (as in PriorCatalogAtEarlierWord); all existing protections are retained. *)
Lemma retain_region parts records zones prefix len b bytes:
catalog_protected_region parts records zones b bytes ->
catalog_protected_region (protect_early_region parts prefix len) records zones b bytes.
Proof. intros((q & n & Known & Lo & Hi) & Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart]. Qed.
Lemma retain_separates parts records zones prefix len r:
catalog_separates_table parts records zones r ->catalog_separates_table(protect_early_region parts prefix len)records zones r.
Proof. intros Sep b len0 Seg;exact(retain_region parts records zones prefix len b len0(Sep b len0 Seg)). Qed.

Theorem scan_out_of_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
88<=w2n bo ->w2n bo+88<=floor ->
scan_out s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segs & recs & zones & Dir & Snap & Ix & Floor & Bound & Regions) Lo Hi.
destruct(protect_catalog_prefix s hp directory segs recs zones floor bo 88 Dir Floor Lo ltac:(lia) Hi Bound)as(D & P).
set(prefix:=bo);set(len:=88)in *.
set(more:=protect_early_region segs prefix len)in *.
exists hp,more,recs,zones;split;[exact D|split].
- destruct Snap as(old & fresh & O & Fs & G & Sep);exists old,fresh;split;[exact O|split;[exact Fs|split;[exact G|]]].
intros item In;exact(retain_separates segs recs zones prefix len item(Sep item In)).
- split.
+ intros h old fresh H O Fs G;destruct(Ix h old fresh H O Fs G)as(r & N & W & Ord & R & A1 & A2 & Sep).
exists r;exact(conj N(conj W(conj Ord(conj R(conj A1(conj A2(retain_separates segs recs zones prefix len r Sep))))))).
+ split;[exact Floor|split;[exact Bound|split]].
* unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(retain_region _ _ _ prefix len _ _ A1)(conj(retain_region _ _ _ prefix len _ _ A2)(conj(retain_region _ _ _ prefix len _ _ A3)
(conj(retain_region _ _ _ prefix len _ _ A4)(retain_region _ _ _ prefix len _ _ A5))))).
* exact P.
Qed.
End Qz1f7e.

Module Qz1f7f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz103b.
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import Qz103c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* record_pre_state_read with a transaction-table key keeps every owned word of the block/transaction table group. *)
Theorem block_mark_from_peer_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Addr Fit Query Run.
pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(active_block_peer_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Me Ge Member Se T K V Fit Q Body)as(New & Words & _).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros b len a Own C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a Own C).
Qed.
End Qz1f7f.
