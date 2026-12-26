From Candidate Require Import ProofBatch0069 ProofBatch0061 ProofBatch0046 ProofBatch0068 ProofBatch0053 ProofBatch0043 ProofBatch0018 ProofBatch0026 ProofBatch0048 ProofBatch0051 ProofBatch0034 ProofBatch0047 ProofBatch0054 ProofBatch0005 ProofBatch0021 ProofBatch0001 ProofBatch0055 ProofBatch0042 ProofBatch0022 ProofBatch0000 ProofBatch0014 ProofBatch0023 ProofBatch0015 ProofBatch0067 ProofBatch0013 ProofBatch0038 ProofBatch0004 ProofBatch0049 ProofBatch0044 ProofBatch0066 ProofBatch0056 ProofBatch0037 ProofBatch0016 ProofBatch0039 ProofBatch0009 ProofBatch0052 ProofBatch0036 ProofBatch0012 ProofBatch0033 ProofBatch0006 ProofBatch0024 ProofBatch0035 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0057 ProofBatch0058 ProofBatch0008 ProofBatch0011 ProofBatch0041 ProofBatch0027 ProofBatch0045 ProofBatch0028 ProofBatch0030 ProofBatch0060 ProofBatch0065 ProofBatch0025 ProofBatch0019 ProofBatch0007 ProofBatch0003 ProofBatch0063 ProofBatch0064 ProofBatch0059.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.

Module Qz1580.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157e Qz1150 Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04 Qz1493 Qzd6b Qz157f Qz342 Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Lemma output_storage_key_binding input ctxt s0 k out p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & Sk).
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keys & _).
exists bs;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 Qzd04.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzd04.block_pointer_after_init) Full));exact B.
- rewrite(proj2(reached_keeps_key _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem output_active_catalog_get_code_and_words input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros a Low Early;exact(active_code_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem output_active_catalog_get_code input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(output_active_catalog_get_code_and_words input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.

Theorem output_active_catalog_ext_code_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_and_words input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

Theorem output_active_catalog_ext_code input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(output_active_catalog_ext_code_observe input ctxt s0 k out s t addr lower rv (fun _=>True)
D Out Site C Bound Front Lo Near Addr U P (fun _ _ _ H=>H) I (fun _ _ _ _ _ _ _ H=>H) Run Time)).
Qed.
End ExternalCode.
End Qz1580.

Module Qz1581.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Qzd14 Qz9ab Qz1459 Qz1448 Qzd78 Qz1a0 Qz7ca Qz9d9 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.
Open Scope N_scope.
Local Opaque evaluate.

Theorem fresh_indexed_keeps_before_block {F}(start s t:state 64 F) lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock s ->indexed_block_tables s bs pl rows n bo arr ->
evaluate(Qz9ab.fresh_tx_call,s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & _ & _ & _ & _ & Keep).
destruct I as(hp & log & buf & items & r & H' & _ & _ & _ & _ & _ & _ & _ & _ & Ranges & _).
assert(Top:w2n bs+80<=w2n hp)
by(exact(proj2(proj2(Ranges bs 80 (or_introl(conj eq_refl eq_refl)))))).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
exact(Keep a Low ltac:(lia)).
Qed.
End Qz1581.

Module Qz1582.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz112f Qzaff Qz5d1 Qz1db Qz9f8 Qzd22 Qzd2e Qz1a0 Qz9b Qzd0f Qz9cc Qz257 ProtectedGlobal Qzb Qz7ca Qz26 Qz45f Qza0 Qz1e3 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_witness_keeps_target input ctxt s0 k sys s t hp target lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->
reached body sys after_block_read s ->has_word sys(strlit "target")target ->
heap_ptr_at s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n heap_limit ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Sys Target)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys after_block_read s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
apply(witness_word_kept s t target rv (path_code _ _ (proj1 M) _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End Qz1582.

Module Qz1583.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz9d3 Qzb11 Qz1123 Qz9d1 Qz9d5 Qz5d1 Qz8a5 Qz9f8 Qzaff Qz45e Qza0 Qz13fa Qz1db Qze13 Qza01 Qz257 Qzb Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst system_fork_return.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Example system_builder_key_checked:keeps_key builder_key after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_builder_key_frame {F}(s t:state 64 F)p:
code s=guest_table ->reached body s p t ->
FLOOKUP(globals t)builder_key=FLOOKUP(globals s)builder_key.
Proof.
intros C At.
exact(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ C system_builder_key_checked At)).
Qed.










Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key: FLOOKUP(globals s)builder_key=Some(ValWord buf);
system_builder_storage_key: storage_key_order bs tx;
system_builder_storage_key_bound: w2n(block_key_address bs)+64<=w2n arr+128;
system_builder_buffer_order: w2n arr+128<=w2n buf;
system_builder_buffer_alignment: aligned 3 buf;
system_builder_buffer_bound: w2n buf+64<=w2n tx;
system_builder_floor: w2n arr+128<=floor
}.
End Qz1583.

Module Qz1584.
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
Import Qz157b Qz1580 Qz157d Qz150d Qz1564 Qzd7f Qzd77 Qz112f Qzd1a Qz9cb Qz9ab Qze76 Qzc41 Qz1581 Qz1582 Qz11 Qz45e Qz2be Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz26 Qz45f Qz1493 Qze13 Qz9af Qz9cc.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Theorem returning_system_catalog_after_ext_code_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh_with_journal start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz15.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(output_active_catalog_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qz1584.

Module Qz1585.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1584 Qz1580 Qz150d Qz1564 Qz156d Qzd7f Qzd77 Qzd80 Qzd7c Qz13fc Qze13 Qz1493 Qz2be Qz9af Qze7d Qze7e Qze80 Qze81 Qz50f Qz9cb Qz350 Qz351 Qz209 Qz63c Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz26 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz1a0 Qz45f Qz45e Qz1567 Qz1bd Qz12c Qz110d Qzcf9 Qz509 Qz1152.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_system_catalog_after_ext_code_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & JournalName & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(Qz63c.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
pose proof(withdrawal_catalog_before_seed ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog Ptr (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Mr Group Before Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next
Group Ptr LowMsg Dom Byte Keep (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(recover_relative_route _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(Target:has_word wrapper(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.

Theorem returning_system_catalog_at_wrapper_before input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_wrapper & w_last & w_msg & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qz1585.

Module Qz1586.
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
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd80 Qzd7f Qzd77 Qzd9b Qzde0 Qzdde Qze8c Qze13 Qze8a Qz7b0 Qz350 Qz348 Qz2c4 Qz4b2 Qz7b5 Qz34d Qzc41 Qz197 Qz45e Qz2be Qz7ca Qz2c1 Qza0 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz26 Qz45f Qz12c Qzdfe Qz96 Qz1d6 Qza14 Qz1567 Qz1bd.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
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
destruct(ordinary_wrapper_packet_reservation wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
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

Theorem returning_system_catalog_at_reserved_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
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
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_process & w_mid & w_frame & w_msg & w_te & w_wrapper & w_returned & w_before & w_last & w_packet & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qz1586.

Module Qz1587.
Import Qzd77.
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
Import Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qzd80.
Import Qzd8c.
Import Qz192 Qzd8d Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Import Qzf12 Qz819 Qze01 Qzd69 Qzd71 Qzd79 Qzd7d.


Theorem runtime_selected_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->
exists hp r,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready s hp r /\
apart_from owns r /\forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r R)as(Ready & Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End Qz1587.

Module Qz1588.
Import Qzd78 Qze12 Qzd80 Qz819.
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
Import Qzd8c.
Import Qzdff Qzd81.
Import Qz145b Qze32 Qze6d Qz145c.
Import Qz146b Qz146a Qz1469 Qz13ec Qzd0f Qz146c Qzf95.
Import Qz146e Qz146f Qz1470 Qz13fb Qz13fc.
Import Qz1472 Qz13fa.
Import Qz1473.
Import Qz9f1 Qz7f8 Qz7b1 Qz7b2 Qza14 Qz7d9 Qz192.
Import Qz1474 Qz1475 Qz988 Qz987 Qze6a Qzf12 Qz7d2 Qz7db Qz7b4 Qz9fa.
Import Qzf0f Qzc45 Qz1587.
Import Qze89 Qzde4 Qz2ef Qzaf Qze7e Qz348 Qzd9c Qz353 Qz4b1 Qzdfe Qz143a Qz209.
Import Qzdaa.
Import Qz1570 Qz345.
Definition packet_apart_at {F}(s:state 64 F)bs bo out address:=
forall hp r,heap_ptr_at s hp ->retained_read_row s hp bo out bs r ->table_address r=address ->
forall b n,retained_read_regions bs r b n ->segment_apart b n out 96.
End Qz1588.

Module Qz1589.
Import Qzdfe Qz9b Qz96.
Import Qz1a0.
Import Qzddf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qzc4 Qz9c Qz9d Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6 Qzb4 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzb0 Qzc7 Qz1db Qz1d5.
Import Qz345 Qz25e.
Import Qz137 Qz346 Qz344 Qz8e.
Import Qz347 Qz1e2 Qza1 Qza2.
Import Qz348 Qz349 Qz311 Qz1e3 Qz1d1 Qz1e Qz2c4 Qz1d0 Qz112.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz34a Qz2d0 Qz171.
Import Qz1d6 Qz136.
Import Qz34d Qz86f Qz7ce Qz9e8 Qz1dd Qz9f5 Qz9f4 Qz1e3 Qz26 Qz7ca Qz7ad Qz2c4 Qz2e4 Qz25e Qz34c Qza0.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdde Qz9f6 Qzd9c Qz34f Qz351 Qz4b6 Qz12c.
Import Qzd7f Qzdfc Qze7e Qz258 Qz2ef.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Definition opening_catalog_names:=map strlit ["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key opening_catalog_names=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz769 Qzea0 Qze9e Qzea1 Qzd80 Qzda6.
Import Qz45f Qz869 Qzecf Qzaf Qz9eb Qzdaa Qzc41 Qz1474 Qz1588.
Lemma process_heap_after_open input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->message_warm_handle after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz1d0.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
destruct(opened_root_heap_words input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(opening_uses_clock e mid _ Body)as Spent.
pose proof(opening_entry_arenas start e (lower+1) M (declaration_base _ _ _ D) Prior Saved AtOpen ltac:(unfold after in Tm;cbn [set_var set_locals clock]in Tm;lia))as Arena.
destruct(open_preserves_arenas e mid _ (path_mapped _ _ _ _ M AtOpen) Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(frame_open_record_order e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs).
Qed.
Lemma active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(process_heap_after_open input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg (proj1 Fields) H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:empty_message after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(message_access_handles s bs tx msg fence first _ Warm)]].
Qed.
End Qz1589.

Module Qz158a.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1589 Qz1564 Qzeb1 Qz1573 Qzd8c Qzecc Qzd7f Qzd77 Qz156d Qz1567 Qz1bd Qz96 Qzd80 Qz1a0 Qzdfe Qze9e Qz9f5 Qz9f6 Qz9f4 Qzdde Qz34c Qz2c4 Qze8c Qz13fc Qz7ca Qz2c1 Qza0 Qzb Qz12c Qz26 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem process_open_before_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz15.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(message_before_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(system_recipient_inputs_frame s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;cbn;tauto).
pose proof(owned_catalog_heap_frame_before s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index) as Owned.
destruct Frame as [Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first).
{ intros [MappedSlot W];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact W|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i).
{ intros i Offset;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem process_open_preserves_owned_before input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz15.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(process_open_before_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.
End Qz158a.

Module Qz158b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1564 Qz1573 Qz1578 Qzd8c Qzecc Qz13fc Qzd7f Qzd77 Qz156d Qz1567 Qz1bd Qz157d Qzd80 Qzdfe Qze9e Qz9f5 Qzdde Qz79a Qze8f Qz34c Qz2c4 Qze8c Qzed1 Qzea3 Qz36b Qzed2 Qz3bb Qz258 Qz3ba Qz4f8 Qzd9f Qza1 Qz63c Qz209 Qz1a0 Qz12c Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_prepare_dispatch_with_outcome {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
(reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M (Rec & Ev & _) Link (Size & Gap & Env & Zero) Inputs Handle Cover Warm C Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:heap_ptr_at depth hp)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(Qz63c.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_before s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals))as Kept.
destruct(@catalog_message_before_at_frame F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE & Bound).
pose proof(message_group_block_rows dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite Frame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in *;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in *;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first).
{ intros Slot;change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite Frame.
change(leaf_table_slot depth msg 152 first).
destruct Slot as [D F'];split;[now rewrite Domain|unfold gas_cell in *;now rewrite Mem]. }
assert(ChildFinish:active_child finish child).
{ unfold active_child.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ed. }
assert(DepthSlots:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite <-Globals;apply(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End Qz158b.

Module Qz158c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1564 Qz1573 Qz1578 Qzd8c Qzecc Qz13fc Qzd7f Qzd77 Qz156d Qz1567 Qz1bd Qz157d Qzd80 Qzdfe Qze9e Qz9f5 Qzdde Qz79a Qze8f Qz34c Qz2c4 Qze8c Qzed1 Qzea3 Qz36b Qzed2 Qz3bb Qz258 Qz3ba Qz4f8 Qzd9f Qza1 Qz63c Qz209 Qz1a0 Qz12c Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz158b.
Theorem system_prepare_dispatch_with_owned_catalog_before {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(system_prepare_dispatch_with_outcome s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised & dispatch & ended & val & finish & Facts & Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End Qz158c.

Module Qz158d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1578 Qzd80 Qzd77 Qz9a8 Qza01 Qzdfa Qz9cc Qzd0f Qz2c1 Qza14 Qza0 Qz11 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,state_frame t=state_frame s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F) addr rv:
mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm (AtFrame u m Frame U) Ticket Key Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me (AtFrame z en Entry Zt) Ticket Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.




Theorem owned_catalog_optional_account_before ceiling(s t:state 64 F) addr rv:
mapped s ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(owned_catalog_mark_transaction_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(owned_catalog_mark_block_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.

End OwnedAccountLookup.
End Qz158d.

Module Qz158e.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1559 Qz155b Qz1564 Qz1567 Qz1566 Qz14ff Qz14fd Qz14d4 Qz1508 Qz1532 Qz13fc Qzd7f Qzd77 Qza12 Qz819 Qza0c Qz1a0 Qz9b Qz9f8 Qzd22 Qzd2e Qz9cc Qz155a Qze78 Qz45e Qz26 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3 Qz257.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,directory_read_piece en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,directory_read_piece en hp directory parts records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a (Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(directory_piece_bounds en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) Code
(proj2 witness_preserves_index) _ _ Run). }
apply(catalog_reads_before_frame en last hp top directory parts parts records zones ceiling item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes item) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End Qz158e.

Module Qz158f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1578 Qz158d Qz158e Qzd80 Qzecc Qzea5 Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qz9cc Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_owned_catalog_optional_before input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out opt s ->
reached Qz15.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qz158f.

Module Qz1590.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz158f Qz1578 Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz1564 Qzd80 Qzdfd Qzdfe Qzecc Qzd77 Qzd7f Qza01 Qz2be Qz26 Qz45e Qzb1 Qza0 Qza27 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_owned_catalog_account_before input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_before input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
End Qz1590.

Module Qz1591.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz157c Qz1567 Qz1576 Qzd7f Qza12 Qzd77 Qzd97 Qza01 Qze0e Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz848 Qz84d Qz1a0 Qz80b Qz819 Qz9a8 Qz9a9 Qz1bd Qza0 Qz12c Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem catalog_code_mark_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(withdrawal_catalog_before_same_frame s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_before en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_before_same_frame fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qz1591.

Module Qz1592.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1529 Qz1580 Qz1591 Qz1505 Qz1533 Qz1508 Qz1564 Qz1566 Qz1567 Qz14fd Qz14d4 Qz1532 Qz13fc Qz1509 Qze0e Qzd7f Qzd77 Qza01 Qzc42 Qza0c Qza12 Qz819 Qzd5 Qz1a0 Qz1493 Qz2be Qz26 Qza1 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1e Qz15 Qz2ef Qz1e3.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma active_catalog_storage_key_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H).
pose proof(catalog_pieces_apart s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered (proj1 Disjoint) (proj2 Disjoint) b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(catalog_directory_storage_key_frame s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(catalog_snapshot_frame s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Full)as(item & Name & _ & Order & Ready & _).
refine(catalog_reads_before_frame s t hp hp directory parts parts records zones ceiling item
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem output_active_catalog_get_code_before input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t (block_key_address bs) rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(active_catalog_storage_key_before s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_before s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_before u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_before mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qz1592.

Module Qz1593.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1590 Qz1578 Qz1592 Qz1567 Qzebd Qz1564 Qzd80 Qze13 Qzecd Qz79a Qzecc Qzd77 Qza01 Qz2be Qz26 Qz45e Qzc41 Qza27 Qza0 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Theorem system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_before input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_before input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qz1593.

Module Qz1594.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1580 Qz157d Qz1564 Qzd7f Qzd77 Qze8c Qzea4 Qz79a Qze8f Qzde9 Qze93 Qz9cb Qz136 Qz1bd Qz36b Qz2be Qz45e Qza01 Qz12c Qza0 Qz2c1 Qz7ca Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qzd80 Qzebd Qz1593 Qz1578 Qzecc Qz1567 Qz96 Qz956 Qze9e Qz876 Qz79c Qz37d Qz257 Qzd8c Qze13 Qzd79 Qz209 Qzd8a Qz80b Qz819 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Definition after_dispatch_recipient_code:=local_tail recipient_code_site.

Theorem system_dispatch_recipient_owned_catalog input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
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
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz1594.

Module Qz1595.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzeab Qze98 Qz156d Qzd7f Qz1567 Qz1564 Qzd77 Qz136 Qz96 Qz99 Qz1a0 Qz9b Qz1e Qz15 Qzf Qz1d0 Qz1dd.
Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delegation_fee_catalog_before {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_before s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1595.

Module Qz1596.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzeac Qze99 Qzd8c Qzd80 Qz84d Qzd78 Qza12 Qz89e Qzd7b Qzc45 Qzd7a Qza0c Qz819 Qz1a0 Qz9b Qz1bd Qze98 Qza0 Qzb Qz12c Qzf Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate.

Theorem warm_message_retains_peers {F}(s t:state 64 F) child tab key bs tx msg fence first owns:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_warm,s)=(None,t) ->
exists hp old fresh warm,heap_ptr_at s hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
instance_group s hp owns((old++fresh)++warm) /\
List.NoDup(map table_address((old++fresh)++warm)) /\
forall peer b len a,List.In peer((old++fresh)++warm) ->table_address peer<>tab ->
instance_segments peer b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G Run.
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
destruct G as(hp & old & fresh & warm & Ptr & A & Limit & Bs & Tx & Msg & Top & End
& Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds).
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
{ change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Ptr. }
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact Block|split;[exact Tr|split;[exact Warm|split;[exact Group|split;[exact Unique|]]]]]].
intros peer b len a InPeer Diff Segment Cell.
pose proof(proj1(proj1 Group peer InPeer))as ReadyPeer.
pose proof ReadyPeer as(Floor & W & Str & Contents).
destruct(table_contents_segments _ _ _ _ _ _ Contents Floor Str b len Segment)as(Low & Length & High).
assert(Away:forall c bytes,instance_segments item c bytes ->segment_apart b len c bytes).
{ intros c bytes Chosen.
exact(proj2 Group item peer InItem InPeer ltac:(congruence) b len c bytes Segment Chosen). }
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Output,<-Input.
exact(instance_setter_observes_segment setter last hp item key (n2w 1) rv b len R Ms P Limit
ltac:(now rewrite <-Addr) Key V Low Length High Away SetRun a Cell).
Qed.
End Qz1596.

Module Qz1597.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze99 Qzead Qz1596 Qzecc Qzd8c Qzd80 Qzd7f Qzd77 Qz1564 Qz14d4 Qz14fe Qz14fd Qz1532 Qz1566 Qz1567 Qz1508 Qz14ff Qz1507 Qz1506 Qz145a Qzc45 Qz84d Qzd78 Qz89e Qzd79 Qzd7b Qza12 Qza0c Qz80b Qz819 Qz1a0 Qz9b Qz1bd Qze98 Qz7f5 Qz5cc Qz382 Qz432 Qz257 Qz13fc Qza0 Qzb Qz12c Qzf Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition warm_catalog_family f := bool_decide(f=strlit "warm_address") || setter_family f.
Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qz257.entry_ok k warm_catalog_family)(functions guestAst) &&
keeps_key k warm_catalog_family delegated_warm)
[strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem warm_message_retains_fenced_catalog {F}(s t:state 64 F) child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:allocated_through(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Hp|lia]. }
destruct(setter_keeps_frontier (w2n hp) setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(run_keeps_key _ _ C (delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(warm_message_observes_segment s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:active_block_transaction_tables s bs pl rows n bo arr tx log builder)
by(exact(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:instance_group s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item (in_or_app _ _ _ (or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q (in_or_app _ _ _ (or_introl R)) (in_or_app _ _ _ (or_introl Q)) Ne). }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->table_address r<>tab).
{ destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell s msg 152=Word(table_address selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite (map_app table_address pre) in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh)++map table_address pre)
(map table_address post)(table_address selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(table_groups_data_frame s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a (in_or_app _ _ _ (or_introl In)) (OldPeers r In) Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(directory_piece_bounds s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1 Reads b len D);lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:instance_ready t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2 Reads item Index Ready b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _ (or_introl eq_refl)) DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros high post fresh' H' B' T' G';unfold heap_ptr_at in H';unfold heap_ptr_at in Top.
rewrite Top in H';injection H' as <-.
destruct(record_groups_agree t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(catalog_reads_before_frame s t hp top directory segments segments records zones ceiling item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End Qz1597.

Module Qz1598.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzeae Qz1595 Qz1597 Qz1567 Qz156d Qzd80 Qzd8c Qzecc Qzd77 Qz136 Qz1bd Qze98 Qz7a1 Qz1564 Qz1a0 Qz80b Qz819 Qz12c Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qzb Qza0 Qz1e3 Qz2ef.

Open Scope N_scope.
Local Opaque evaluate.

Theorem finished_warming_catalog {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
exact(proj2(active_catalog_older_frame_before copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge Before.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(returning_delegation_fee_catalog_before s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write Before.
exact(proj2(warm_message_retains_fenced_catalog s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qz1598.

Module Qz1599.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz1594 Qz1564 Qzd7f Qzd77 Qz156d Qz1567 Qz1bd Qz96 Qze9e Qz136 Qz36b Qz13fc Qzdea Qze94 Qze98 Qzeb6 Qzeaf Qze9d Qzd7d Qze8f Qzeaa Qz7a1 Qzd5 Qza0 Qz1e3 Qz1d0 Qz1dd Qz1e Qz15 Qzf Qzd Qz1598 Qzd8c Qz80b Qzd80 Qz12c Qz1a0 Qz9b Qz63c Qz209 Qzb Qz2ef.
Open Scope N_scope.
Local Opaque evaluate.

Definition dispatch_catalog_after_address_copy {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).

Theorem dispatch_catalog_through_delegation_copy {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_catalog_after_address_copy s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_catalog_after_address_copy.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]].
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz63c.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.
End Qz1599.

Module Qz159a.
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
Import Qz1593 Qz1578 Qz1567 Qzeaa Qzeb6 Qz918 Qze98 Qz7a1 Qzd80 Qzd7d Qzd77 Qzd8c Qz80b Qza01 Qz79a Qze13 Qz2be Qz26 Qza14 Qz1d0 Qz1dd Qz2ef Qzf Qzd Qzb Qz1e Qz15 Qz1e3 Qza0 Qz7ca Qz2c1 Qz45e.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

Theorem delegated_code_owned_catalog_before input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz159a.

Module Qz159b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1571 Qz1567 Qz13fc Qzeb3 Qzeb5 Qzed3 Qzeaa Qz79a Qz4f8 Qz136 Qz96 Qze98 Qze96 Qz257 ProtectedGlobal Qz258 Qz12c Qzd8c Qzd80 Qzd77 Qz209 Qz1a0 Qz9b Qza0 Qz7ca Qz2c1 Qz3c6 Qz2ef Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1e3 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Example delegated_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.

Local Lemma dispatch_catalog_message_frame (s t:state 64 F) p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k depth) p (Check k In) s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(catalog_outside_message_frame s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover (path_mapped _ _ _ _ M At) G Bound Ptr Top Domain Byte
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.

Theorem delegated_result_catalog_before (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(delegated_result_tables en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem final_dispatch_catalog_before (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qz159b.

Module Qz159c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1599 Qz159a Qz159b Qz1594 Qz1567 Qzeb1 Qze96 Qz1578 Qzeaf Qze9d Qzeaa Qze98 Qz4f8 Qz136 Qz36b Qz79a Qze8f Qzd80 Qzd8c Qzd7d Qzd77 Qze13 Qza01 Qz2be Qz26 Qz45f Qz12c Qz45e Qz7ca Qz2c1 Qza14 Qza0 Qz2ef Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1e3 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem normal_system_dispatch_owned_catalog input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
dispatch_catalog_after_address_copy post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intros s At Tables Catalog Final.
destruct(final_dispatch_catalog_before dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split.
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_before_same_frame last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before). }
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- exact(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_owned_catalog_before input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & Tables & Code).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(delegated_result_catalog_before dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
apply(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qz159c.

Module Qz159d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import Qzed1 Qze92 Qz1573 Qzd8c Qz13fc Qz1567 Qzd80 Qzd7f Qzd77 Qzecc Qzd9f Qzdfe Qz1a0 Qz34c Qz2c4 Qz63c Qza1 Qz1e3 Qza0 Qz209 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate.

Theorem prepared_owned_catalog_after_child {F}(after finish final:state 64 F) child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
journal_child_exit false after finish final (ValWord child) ->
active_child finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
message_tables_owning finish bs tx msg fence first owns ->
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish.
Proof.
intros Cover (launch & At & Data & Run) Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(Qz63c.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Top:heap_ptr_at launch hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(owned_catalog_heap_frame finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Names))as(Warm & Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold active_child;now rewrite Names|]]].
exact(conj Warm(conj Before Mem)).
Qed.
End Qz159d.

Module Qz159e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qz1599 Qzeb0 Qzeb1 Qz7a1 Qz1567 Qz156d Qzd80 Qzd7f Qzd77 Qzd8c Qzecc Qz1a0 Qz9b Qz15 Qz2ef Qz1e Qzf Qzd Qz1dd Qz1d0 Qza1 Qza0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate.

Theorem exceptional_delegation_owned_catalog {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->dispatch_catalog_after_address_copy s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M (gate & ended & Here & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns).
rewrite Exit;exact(raised_delegation_tables gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & ws & Ptr & Al & High & _).
assert(Top:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Globals;exact Ptr).
pose proof(proj2(active_catalog_older_frame_before copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Mc Block Catalog Ptr Top Al (conj(N.le_refl _)High) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(withdrawal_catalog_before_same_frame last t bs pl rows n bo arr tx log buf cell directory floor _ (eq_trans Exit End) Last).
Qed.
End Qz159e.

Module Qz159f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzb Qz136 Qz96 Qz12c Qzd9e Qz9f4 Qzd9f Qzf50 Qz1e2 Qzc4 Qz9d Qz9c Qz3c6 Qz2c1 Qzc7 Qz9f6 Qz1d0 Qz1dd Qz7f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qzf52 Qzeb2 Qzd8c Qz9b Qz1a0 Qz2ef Qze7e Qz258 Qz362.
Lemma heap_away_child child a:frame_record child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L & Bound & _) Low i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma refill_call_heap_word {F}(s t:state 64 F)child a:
mapped s ->frame_record child ->active_child s child ->w2n a<scratchStart ->evaluate(refill_call,s)=(None,t) ->
locals t=locals s /\active_child t child /\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in *.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(active_child mid child);unfold active_child;rewrite(full_globals_sound _ _ (preserves_key_sound _ 0) _ Check en mid _ (proj1 M) Body);exact Ev|].
apply(refill_frame_writes en mid child left spill v Ev L0 S Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma halt_call_heap_word {F}(s t:state 64 F)child err a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "perr")err ->w2n a<scratchStart ->
evaluate(halt_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
apply(halt_frame_writes en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma cleanup_heap_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n a<scratchStart ->a<>(msg+n2w 48)%w ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & _ & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply(heap_away_child child a Fr Low);lia].
Qed.
End Qz159f.

Module Qz15a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzb Qz136 Qz96 Qz12c Qzd9e Qz9f4 Qzd9f Qzf50 Qz1e2 Qzc4 Qz9d Qz9c Qz3c6 Qz2c1 Qzc7 Qz9f6 Qz1d0 Qz1dd Qz7f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qzf52 Qzeb2 Qzd8c Qz9b Qz1a0 Qz2ef Qze7e Qz258 Qz362.
Import Qz159f Qza0 Qz3ba Qzf50 Qzf51 Qzf53 Qze16 Qz7ca Qz25e Qzdfd.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cleanup_message_tables {F}(s t:state 64 F) child bs tx msg fence first owns bank err rv:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores Checks s t _ (proj1 M) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_fields_frame s t bs tx msg fence first owns hp hp [48] _ Reg G H _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- intros i [<-|[]];lia.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- intros a Bound Away;exact(cleanup_heap_word s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48 (or_introl eq_refl)) Run).
Qed.
Theorem matched_handler_tables {F}(start h t:state 64 F) lower child bs tx msg fence first owns rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
owns fence(w2n first-w2n fence) ->message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->message_tables_owning t bs tx msg fence first owns.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
assert(Gu:message_tables_owning u bs tx msg fence first owns)by(change(message_tables_owning(state_frame u)bs tx msg fence first owns);now rewrite Frame).
apply(cleanup_message_tables u t child bs tx msg fence first owns bank err rv (mapped_preserved _ _ _ _ Call Mh) Fr);try assumption.
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;rewrite Names;exact Msg.
- unfold has_word;rewrite Names;exact Bank.
- unfold has_word;rewrite Names;exact Err.
Qed.
End Qz15a0.

Module Qz15a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz159f Qzf51 Qzf52 Qzf50 Qzf53 Qze16 Qz3ba Qzd9f Qz7ca Qz136 Qz258 ProtectedGlobal Qz257 Qz7f7 Qzb Qz2c1 Qz15 Qz1e Qz2ef Qzf Qzd Qz1dd Qz1d0 Qza1 Qza0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate.

Theorem matched_handler_footprint {F}(start h t:state 64 F) lower child msg rv keys:
forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)keys=true ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
(forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
split.
- intros k I;rewrite forallb_forall in Check.
rewrite(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest).
now rewrite(f_equal (@globals _ _) Frame:globals u=globals h).
- assert(Evu:active_child u child)by(change(active_child(state_frame u)child);now rewrite Frame).
assert(Msgu:has_word u(strlit "msg")msg)by(unfold has_word;now rewrite Names).
assert(Banku:has_word u(strlit "prep_reservoir")bank)by(unfold has_word;now rewrite Names).
assert(Erru:has_word u(strlit "perr")err)by(unfold has_word;now rewrite Names).
intros a Older Away;rewrite(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu Msgu Banku Erru Older Away Rest).
now rewrite(f_equal (@memory _ _) Frame:memory u=memory h).
Qed.
End Qz15a1.

Module Qz15a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15a0 Qz15a1 Qz1571 Qz1567 Qz156d Qzd80 Qzd7f Qzd77 Qz13fc Qz7ca Qzd9f Qzf50 Qz3ba Qze16 Qz9b Qz1a0 Qz136 Qz96 Qzd8c Qz258 ProtectedGlobal Qz257 Qzb Qz15 Qz1e Qz2ef Qzf Qzd Qz1dd Qz1d0 Qza0 Qz1e3.
Open Scope N_scope.
Local Opaque evaluate.

Definition cleanup_catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Example cleanup_checks_catalog:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)cleanup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_handler_owned_catalog {F}(start h t:state 64 F) lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
withdrawal_catalog_before h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(matched_handler_tables start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(matched_handler_footprint start h t lower child msg rv cleanup_catalog_keys cleanup_checks_catalog
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(catalog_outside_message_frame h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte (Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) _).
intros a Older Away;apply Words.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz15a2.

Module Qz15a3.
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
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd80 Qzd7f Qzd77 Qzd9b Qzde0 Qzdde Qze8c Qze13 Qze8a Qz7b0 Qz350 Qz348 Qz2c4 Qz4b2 Qz7b5 Qz34d Qzc41 Qz197 Qz45e Qz2be Qz7ca Qz2c1 Qza0 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz26 Qz45f Qz12c Qzdfe Qz96 Qz1d6 Qza14 Qz1567 Qz1bd.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz7b0 Qz1159 Qz156f Qz9b0 Qz7b1 Qz10f9 Qz248.
Import Qz1149 Qz34e.
Local Definition outside_incorporation:=outside_names(strlit "process_unchecked_system_transaction"::above_system).
Local Lemma unique_incorporation_site {F} mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside_incorporation)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside_incorporation q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside_incorporation q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_incorporation q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside_incorporation q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_incorporation p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside_incorporation Closed root sys p s
(marked_focused mark outside_incorporation Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside_incorporation Closed root sys p t C Safe B Live) Hit)).
Qed.
Example incorporate_once_checks:
forallb(excluded_entry system_incorporate_site outside_incorporation)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated system_incorporate_site outside_incorporation q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated system_incorporate_site outside_incorporation q))(outside_names above_system)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_incorporation_packet_floor input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv before packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys system_incorporate_then_mark before ->has_word before(strlit "out")packet ->
w2n arr+128<=w2n packet /\w2n bs+80<=w2n packet.
Proof.
intros D start Out Site U P Cut Run S CellFit Seen Held.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_before input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet0 & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
destruct(ordinary_wrapper_result_path wrapper returned msg ptr packet0 (proj1 Mw) Message Region Field Lo R)
as(proc & mid & child & post & ended & stop & _ & _ & _ & _ & _ & _ & _ & _ & MsgEnd & _).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct incorporate_once_checks as(One & Two & Three).
pose proof(unique_incorporation_site system_incorporate_site system_incorporate_then_mark sys _ before One Two Three eq_refl
(path_code _ _ (proj1 M) _ _ At) Next Seen)as <-.
unfold has_word in Held;rewrite bind_same in Held;injection Held as <-.
destruct Warm as(h & os & fs & ws & _ & _ & _ & BsEnd & TxEnd & Fence & _).
lia.
Qed.
End Qz15a3.

Module Qz15a4.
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
Import Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz1149 Qz10fa Qzc9b.
Import Qz350 Qz9cb Qz4b6.
Import Qz15a3 Qz1159.
Import Qz2c4.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition starts_system_process(p:prog 64):=match p with
| Seq(If _ (Raise k _) panLang.Skip)(Seq panLang.Skip (Dec _ _ _ (Dec _ _ _ (DecCall _ _ f _ _))))=>
bool_decide(k=strlit "EvmErr") &&bool_decide(f=strlit "frame_open")
|_=>false end.
Local Abbreviation bad:=(fun p=>negb(separated starts_system_process outside_preparation p)).
Example process_entry_unique_checks:
forallb(excluded_entry starts_system_process outside_preparation)(functions guestAst)=true /\
forallb(excluded_entry bad (outside_names above_system))(functions guestAst)=true /\
excludes_site bad (outside_names above_system) body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_process_unique {F}(s x y:state 64 F):
code s=guest_table ->reached body s process_body x ->reached body s process_body y ->x=y.
Proof.
destruct process_entry_unique_checks as(Closed & Scopes & Body).
exact(unique_system_site starts_system_process process_body s x y Closed Scopes Body eq_refl).
Qed.
End Qz15a4.

Module Qz15a5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz15a4 Qzdde Qz45e Qze13 Qza14.
Definition system_child_keeps_words {F}(sys:state 64 F) lower bs pl rows n bo arr cell (protect:word 64->Prop):Prop:=
forall after last frame msg te tx log buf directory floor fence first target owns,
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached body sys process_child_tail after ->evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->has_word sys(strlit "target")target ->gas_cell after msg 24=Word target ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->gas_cell after frame 112=panSem.Word msg ->empty_message after msg te ->
leaf_table_slot after msg 152 first ->message_warm_handle after frame msg ->system_recipient_inputs after msg bs ->
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
message_tables_owning after bs tx msg fence first owns ->
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory after a.

Theorem system_process_words_from_child input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (protect:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
system_child_keeps_words sys lower bs pl rows n bo arr cell protect ->
forall en end_ frame msg,reached body sys process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),end_) ->has_word en(strlit "msg")msg ->
forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(returning_system_catalog_at_reserved_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_before_message input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(reached_return_time _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:gas_cell after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(system_process_unique sys en process (proj1(path_mapped _ _ _ _ Mo Site)) Enter Body));subst en.
rewrite Call in Process;injection Process as <- <-.
unfold has_word in Name;rewrite Arg in Name;injection Name as <-.
change(memory(state_frame end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ Body TailAt) Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env (FirstChild First) Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End Qz15a5.

Module Qz15a6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz15a4 Qzdde Qz45e Qze13 Qza14.
Import Qz15a5 Qz136 Qz15a1 Qzd9f Qze16 Qz3ba Qz9b.
Theorem system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell (protect:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,protect a ->memory t a=memory s a) ->
(forall raised s t val child msg tx log buf directory floor fence first target owns,
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached body sys dispatch_body s ->evaluate(dispatch_body,s)=(preparation_outcome raised val,t) ->lower<=clock t ->
has_word sys(strlit "target")target ->gas_cell s msg 24=Word target ->frame_record child ->active_child s child ->
leaf_table_slot s msg 152 first ->dispatch_order s(child+n2w 168)%w ->gas_cell s child 112=Word msg ->system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
storage_key_order bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell protect.
Proof.
intros D start Sys U P Prepared Dispatch s t child msg te tx log buf directory floor fence first target owns Cover At Run Time Target TargetWord Sponge Order Floor BufLo BufFit Child Msg Layout Link Empty First Handle Inputs Group Tables Catalog a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as From.
pose proof(path_mapped _ _ _ _ M From)as Ms.
assert(Normal:forall finish,journal_child_exit false s finish t (ValWord child) ->
active_child finish child ->memory finish a=memory s a ->memory t a=memory s a).
{ intros finish (post & Site & Equal & Ready) Ev Same.
assert(Active:active_child post child)by(unfold active_child;rewrite(f_equal snd Equal:globals post=globals finish);exact Ev).
rewrite(Prepared post t child (reached_trans _ _ _ _ _ _ At Site) Active Ready Time a Protected),
(f_equal (fun pair=>fst pair a) Equal:memory post a=memory finish a);exact Same. }
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(system_prepare_dispatch_with_owned_catalog_before s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
Ms Layout Link Empty Inputs Handle Cover Tables Catalog Run)
as[Skip|(raised & dispatch & ended & val & finish & Enter & Eval & End & Journal & Ev & Slot & Recip & HandleD & Gr & Warm & Scans & Leaf & Active & Stable & depth & Prep & Depth & Same & DepthDispatch & Frame)].
- exact(Normal s Skip (proj1(proj2 Layout)) eq_refl).
- assert(Dmem:memory dispatch=memory s).
{ change(memory(state_frame dispatch)=memory s);rewrite Frame;exact(f_equal fst Same). }
pose proof(reached_return_time _ _ _ _ Enter)as Limit;rewrite Run,Eval in Limit;cbn[snd]in Limit.
assert(Tgt:gas_cell dispatch msg 24=Word target)by(unfold gas_cell;rewrite Dmem;exact TargetWord).
assert(SlotOrder:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ From Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Layout Depth Same DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & _);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Dispatch raised dispatch ended val child msg tx log buf directory floor fence first target owns Cover
(reached_trans _ _ _ _ _ _ At Enter) Eval ltac:(lia) Target Tgt (proj1 Layout) Ev (Leaf First) SlotOrder Slot Recip HandleD Order Floor BufLo BufFit Warm Scans a Protected Low)as Kept.
assert(Fin:memory finish a=memory s a).
{ change(memory(state_frame finish)a=memory s a);rewrite End;change(memory ended a=memory s a);now rewrite Kept,Dmem. }
destruct raised;[|exact(Normal finish Journal Active Fin)].
destruct Journal as(h & last & Visit & HF & EvalH & Tail & Names & Snap).
pose proof(reached_return_time _ _ _ _ Visit)as HTime;rewrite Run,EvalH in HTime;cbn[snd]in HTime.
pose proof(evaluate_clock _ _ _ _ EvalH)as StartH.
assert(Ah:active_child h child)by(change(active_child(state_frame h)child);now rewrite HF).
assert(Mh:has_word h(strlit "msg")msg)by(unfold has_word;now rewrite Names).
destruct(matched_handler_footprint start h last lower child msg (ValWord child) [] eq_refl M (declaration_base _ _ _ D) Un Pn
(reached_trans _ _ _ _ _ _ From Visit) ltac:(lia) (proj1 Layout) Ah Mh (Snap Stable) EvalH)as(_ & Words).
pose proof Tables as(hp & os & fs & ws & _ & _ & High & _ & _ & _ & Room & Fit & _).
change(w2n hp<=scratchStart)in High.
change(memory(state_frame t)a=memory s a);rewrite Tail;change(memory last a=memory s a).
rewrite(Words a ltac:(lia) ltac:(intros E;subst a;rewrite frame_slot_offset in Low by(pose proof(w2n_lt hp);lia);lia)).
change(memory(state_frame h)a=memory s a);rewrite HF;exact Fin.
Qed.
End Qz15a6.

Module Qz15a7.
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
Import Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz1149 Qz10fa Qzc9b.
Definition execute_suffix_mark(p:prog 64):=match p with
| Seq(Call _ f _) _=>bool_decide(f=strlit "execute_block") |_=>false end.
Definition outside_execute:=outside_names(List.map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example execute_suffix_unique_check:
forallb(excluded_entry execute_suffix_mark outside_execute)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated execute_suffix_mark outside_execute p)) Qz15.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem unique_execute_suffix_state {F}(start s t:state 64 F):
code start=guest_table ->reached Qz15.entry_call start execute_suffix s ->
reached Qz15.entry_call start execute_suffix t ->s=t.
Proof.
intros C A B;destruct execute_suffix_unique_check as[Closed Static].
exact(unique_marked_state _ _ Closed Qz15.entry_call start execute_suffix s t C Static eq_refl A B).
Qed.
End Qz15a7.

Module Qz15a8.
Import Qza14 Qza0 Qz197 Qz1d5.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qz45f Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzd5a Qzd57 Qz2c0 Qz3b0 Qz8a Qz99 Qzd43 Qzd5b Qz2be Qzc7f Qzb66 Qz1d1 Qz12c.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F) si pl bs:
has_word entry(strlit "si")si ->withdrawal_objects entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached block_body entry(function_body guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached block_body entry output_init s /\reached output_init s(function_body guestFn_process_unchecked_system_transaction)sys /\
state_frame s=state_frame entry /\withdrawal_inputs s pl rows n bs.
Proof.
intros Si (Obj & rows & n & Rslot & Nslot & Rlow & End) Bs Gap Size Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v |- _=>
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W);
unfold has_word in X;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply bind_other;[discriminate|apply bind_same]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qzc44 Qza01.
Import Qz1146 Qz15a7.
Theorem initialized_output_target_payload input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
has_word sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+16<=w2n pl /\reached Qz15.entry_call start output_init s /\reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr /\w2n bs<=w2n hdr /\withdrawal_inputs s pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(initialized_execute_suffix_group input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & Floor & T & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
destruct(system_execute_suffix_operand input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)
as(s' & si' & unused_pl & unused_bs & unused_hp & _ & _ & Visit' & _ & Slot & Front' & Bound & _).
assert(s'=s)by(exact(unique_execute_suffix_state start s' s (evaluate_decls_functions _ guestAst s0 D) Visit' Visit));subst s'.
unfold has_word in Slot;rewrite Si in Slot;injection Slot as <-.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with has_word ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:has_word entry(strlit "si")si)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached Qz15.entry_call start block_body entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out & rows & n & R & Rsys & Eq & W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(initial_block_tables(state_frame out)bs);rewrite Eq;exact Group]]]]]]].
+ change(allocated_through(w2n hdr)(globals(state_frame out)));rewrite Eq;exact Floor.
+ change(sponge_block_table (state_frame out) hdr);rewrite Eq;exact T.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz15a8.

Module Qz15a9.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce9 Qzcea Qz2be Qzce4 Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e.
Import Qzd5c Qzd5e Qzd5b.
Import Qz2bb Qzd9 Qz2bd Qz318 Qz96 Qz9b Qzc96 Qz1bd.
Import alignment.
Import Qzcf1.


Import Qzc44 Qza01.
Import Qz15a8.
Theorem initialized_cleared_target_payload input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
has_word sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+16<=w2n pl /\reached Qz15.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\w2n bs<=w2n hdr /\withdrawal_inputs t pl rows n bs /\leaf_table_slot t bo 64(n2w 0) /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(initialized_output_target_payload input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s & hdr & pl & rows & n & bs & Earlier & At & R2 & Floor & T & Below & W & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
pose proof(output_initialize_withdrawals _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia) W A B)as Wt;destruct(initialized_output_prefix_frame _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:initial_block_tables t bs).
{ apply(initial_block_tables_frame s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qz15a9.

Module Qz15aa.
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
Import Qzc44 Qza01.
Import Qz15a9.
Theorem initialized_beacon_target_payload input ctxt s0 k sys lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
has_word sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+16<=w2n pl /\reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo /\w2n bo+88<=w2n arr /\output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables b bs /\installed_builder_regions b (w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(initialized_cleared_target_payload input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & Earlier & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(prepare_request_allocation s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(publish_request_array u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(request_array_reaches_builder v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(old_input_frame s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:initial_block_tables b bs).
{ apply(initial_block_tables_frame s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(same_builder_initialization s b bb (proj1 Ms) B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout;pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Fb))) H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with installed_builder_regions ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(old_input_frame b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:initial_block_tables post bs)by(apply(initial_block_tables_frame b post bs Gb Dom);intros;apply Kt;lia).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qz15aa.

Module Qz15ab.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz112f Qzaff Qz5d1 Qz1db Qz9f8 Qzd22 Qzd2e Qz1a0 Qz9b Qzd0f Qz9cc Qz257 ProtectedGlobal Qzb Qz7ca Qz26 Qz45f Qza0 Qz1e3 Qz15 Qz1e Qzf Qzd Qz1dd Qz1d0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz15aa Qz114a Qzcf0 Qzd5b Qz45e.
Theorem system_payload_witness_geometry input ctxt s0 k b sys p s pl target lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start body sys ->has_word sys(strlit "target")target ->lower<=clock sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached body sys p s ->exists nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n target /\w2n sponge_frontier<=w2n target /\w2n target+16<=w2n pl.
Proof.
intros D start Beacon Local Root T Cut U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_beacon_target_payload input ctxt s0 k sys lower target D Root Cut U P T)
as(b' & hdr & bo & arr & pl' & rows & n & bs & Earlier & Visit & _ & _ & _ & _ & (Pl & _) & _).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) Visit Beacon));subst b'.
unfold has_word in Pl;rewrite Local in Pl;injection Pl as <-.
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Root T)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys p s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib.
Qed.
End Qz15ab.

Module Qz15ac.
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
Import Qzd78.
Import Qz1448 Qz1458 Qz1457 Qzc42 Qz13fc.
Import alignment.
Import Qz1459 Qz150a Qz14d4 Qz14ff Qz1509 Qza01 Qz45e.

Theorem first_beacon_catalog input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b first bo arr pl rows n bs,reached Qz15.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\
indexed_block_tables first bs pl rows n bo arr /\
exists hp directory parts buf,
catalog_directory first hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views first hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & _ & _ & _ & Rlow & Rhi & _);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & After & _).
pose proof(prepared_indexed_block first bs pl rows n bo arr ltac:(lia) ltac:(lia) Builder Prepared)as Indexed.
destruct(prepared_block_catalog first bs pl rows n bo arr ltac:(lia) Gap ltac:(lia) Prepared)as(front & directory & last & buf & Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
exists front,directory,(Qz14c0.directory_segments directory last front),buf;exact Catalog.
Qed.
End Qz15ac.

Module Qz15ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Lemma find_represented_catalog_row {F}(s:state 64 F)bs rows members spec:
List.Forall2(represents_block_row s bs)rows members ->List.In spec rows ->
exists r,List.In r members /\represents_block_row s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item & I & R);exists item;split;[now right|exact R].
Qed.
Theorem active_group_journal_read_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->heap_ptr_at s hp ->
w2n sponge_frontier<=w2n bs ->
(forall b k,journal_output_regions(block_key_address bs)log bo arr b k ->segment_apart b k bs 80) ->
exists tab,owned_block_read_layout s hp bs tab(journal_output_regions(block_key_address bs)log bo arr).
Proof.
intros(top & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & B & _ & Bl & Tr & Unique & Gr & Bounds) Hp Floor Sep.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(find_represented_catalog_row s bs _ _ account_index_table Bl (ltac:(apply in_or_app;right;now left)))
as(r & In & Slot & Width & Stride).
change(table_bytes r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(Ready & Apart).
assert(Shape:r=address_table(table_address r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(table_address r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(table_address r)88 (or_introl (or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))) Head)as S.
unfold segment_apart in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(table_address r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(address_instance_as_table s hp (table_address r)(table_arrays_at r)).
- now rewrite <-Shape.
- rewrite <-Shape;intros b k p m R S;exact(Apart b k p m (or_introl(or_intror(or_intror(or_intror(or_introl R))))) S).
Qed.
End Qz15ad.

Module Qz15ae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Theorem snapshot_recovers_block_views {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf parts records zones:
heap_ptr_at s hp ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones ->
separated_builder_index s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones ->
block_catalog_views s hp bs parts records zones.
Proof.
intros Hp (old & fresh & B & T & G & Sep) Index.
destruct(Index hp old fresh Hp B T G)as(r & Key & _ & _ & Ready & _ & _ & Safe).
split.
- intros items Bind All.
assert(E:items=old).
{ apply(bound_instance_list_unique s hp hp bs _ items old Bind B All).
intros x In;exact(proj1(proj1 G x(in_or_app _ _ _ (or_introl In)))). }
subst items;intros x I;exact(Sep x(in_or_app _ _ _ (or_introl I))).
- intros q K Q;rewrite Key in K;injection K as Eq.
assert(r=q)by(exact(reusable_address_unique s hp hp r q (fresh_instance_is_reusable s hp r Ready)
(fresh_instance_is_reusable s hp q Q) Eq));now subst.
Qed.

Theorem scan_recovers_prior_withdrawal_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
block_payload_words s pl rows n bs ->(exists idx,journal_output_state s bo arr idx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
w2n arr+128<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros (hp & old & fresh & H & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & G & Bounds)
(top & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Payload Journal Log Buf Al Lo End Before KeyEnd.
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
destruct(Ix hp old fresh H Bl Tr G)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+ split.
* intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(Q & Sep).
split;[exact Q|intros b k p m R S;exact(Sep b k p m (or_introl R) S)].
* intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+ split;[rewrite map_app in Unique;exact(NoDup_app_remove_r _ _ Unique)|split;[intros b k R;exact(Bounds b k(or_introl R))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes [Prefix|[(-> & ->)|(peer & In & Segment)]] Piece.
* exact(Apart b len p bytes (or_introl Prefix)Piece).
* pose proof(proj2(instance_span s hp r p bytes Ready Piece));right;lia.
* apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+ exact(snapshot_recovers_block_views s hp bs pl rows n bo arr tx log buf parts records zones H Snap Ix).
+ destruct Regions as(B & _ & Cell & K & S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj B(conj Cell(conj K S))))))).
Qed.
End Qz15ae.

Module Qz15af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Import Qz84f.
Import Qz15ad Qz15ae Qz1583.
Import Qzd04 Qzff3 Qz9af Qz1d0 Qza0 Qz7b0 Qz432 Qz1a0 Qz209.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_early_catalog_cells(pl bo a:word 64):Prop :=
List.In a [(pl+n2w 48)%w;(pl+n2w 56)%w;(bo+n2w 56)%w;(bo+n2w 64)%w].
Lemma early_catalog_field_owned bs pl rows n log bo arr builder tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->system_early_catalog_cells pl bo a ->
exists b len,withdrawal_block_regions bs pl rows n log bo arr builder tx b len /\contained_word b len a.
Proof.
intros P B [<-|[<-|[<-|[<-|[]]]]].
all: first [exists pl,64;split;[right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]
|exists bo,72;split;[right;right;right;left;left;right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]].
Qed.
Lemma early_catalog_fields_from_region_frame {F}(s t:state 64 F)bs pl rows n log bo arr builder tx:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
(forall b len a,withdrawal_block_regions bs pl rows n log bo arr builder tx b len ->
contained_word b len a ->memory t a=memory s a) ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros P B Keep a Cell;destruct(early_catalog_field_owned bs pl rows n log bo arr builder tx a P B Cell)as(b & len & R & Own).
exact(Keep b len a R Own).
Qed.
End Qz15af.

Module Qz15b0.
Import Base Classical.
Import words.
Import Qz15af Qz96.
Open Scope N_scope.

Lemma early_system_cells_outside_scratch (pl bs scratch bo:word 64):
w2n pl+64<=w2n bs ->w2n bs<=w2n scratch ->w2n scratch+52<=w2n bo ->
w2n bo+72<=dimword 64 ->forall a,system_early_catalog_cells pl bo a ->
w2n pl<=w2n a /\ (w2n a+8<=w2n scratch \/ w2n scratch+52<=w2n a).
Proof.
intros P B S E a [<-|[<-|[<-|[<-|[]]]]];
rewrite frame_slot_offset by lia;lia.
Qed.
End Qz15b0.

Module Qz15b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qzd0f Qz9cc Qza14 Qza0 Qz822 Qza27 Qz11 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Import Qzd7b Qzd79 Qzd78 Qz819.
Import Qz157d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (Qz157d.active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Theorem active_catalog_optional_account_regions {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_and_regions x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem output_active_catalog_optional_regions input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out opt s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx b len ->contained_word b len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_regions s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qz15b1.

Module Qz15b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qzb1 Qz157c Qz1564 Qz1559 Qz155b Qzdfe Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Import Qzd7b Qzd79 Qzd78 Qz819.
Import Qz15b1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).

Theorem output_active_catalog_account_regions input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,(forall base len a,plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx base len ->contained_word base len a ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_regions bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _ & _ & _ & _ & _ & _ & Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R [Low HighWord];destruct(Range _ _ R)as(Bottom & _ & Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ActiveAccountLookup.
End Qz15b2.

Module Qz15b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157e Qz1150 Qz1537 Qz1509 Qz14eb Qzd02 Qz9af Qz9b0 Qz84f Qz257 Qzd04 Qz1493 Qzd6b Qz157f Qz342 Qz157d Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz157c Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qzdf8 Qz9a8 Qzdfa Qz9cc Qza14 Qza0 Qz822 Qza27 Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz155a Qze78 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Import Qzd78 Qz819.
Import Qz15b2 Qz1580.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem output_active_catalog_get_code_and_regions input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall base len a,withdrawal_block_regions bs pl rows count log bo arr builder tx base len ->contained_word base len a ->
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory s a).
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros base len a Region Own Apart;exact(active_code_region_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run base len Region Own Apart). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem output_active_catalog_ext_code_regions input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall x y,(forall base len a,withdrawal_block_regions bs pl rows count log bo arr builder tx base len ->contained_word base len a ->
(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_regions bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P (fun x y Keep=>Preserve x y (fun base len a R W _=>Keep base len a (or_introl R) W)) (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_and_regions input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ExternalCode.
End Qz15b3.

Module Qz15b4.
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
Import Qz157b Qz1580 Qz157d Qz150d Qz1564 Qzd7f Qzd77 Qz112f Qzd1a Qz9cb Qz9ab Qze76 Qzc41 Qz1581 Qz1582 Qz11 Qz45e Qz2be Qz15 Qzf Qzd Qz1d0 Qz1dd Qz1e Qz2ef Qz1e3 Qz2c1 Qz7ca Qzb Qza01 Qza0 Qz26 Qz45f Qz1493 Qze13 Qz9af Qz9cc.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz15ab Qz15af Qz15b0 Qz15b3 Qzd71 Qzd5b Qzd78 Qz819 Qzd79 Qza01 Qz84f Qz1a0 Qz96 Qzcf0 Qzd2e Qzd22 Qz9f8.
Import Qz30c.
Theorem ext_code_keeps_catalog_cells input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
reached body sys ext_body en ->has_word sys(strlit "target")target ->has_word en(strlit "addr")target ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,system_early_catalog_cells pl bo a ->memory last a=memory en a.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys ext_body en pl target lower D Beacon Local Root T Time U P Visit)
as(nib0 & N0 & Nlow & Sponge & PlLow).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(early_system_cells_outside_scratch pl bs (block_key_address bs) bo PlEnd ltac:(lia) ltac:(lia) ltac:(lia) a Field)as(Above & Apart).
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(lia) ltac:(lia) Field)as(base & len & R & W).
refine(proj2(output_active_catalog_ext_code_regions bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv (fun st=>memory st a=memory en a) D Out Ext (conj Tables Cat)
Floor ltac:(lia) Low Near Addr U P (fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen) eq_refl _ Run Cut)).
intros v z ret AtV (Group & _) TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len (or_introl R))as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ v pl target lower D Beacon Local Root T Time U P AtW)
as(nib & Nib & NibLow & Sp & _).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold contained_word in W;lia).
refine(eq_trans _ Seen).
apply(witness_word_kept v z a ret (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia) ltac:(lia) U P Witness TimeZ).
Qed.
End Qz15b4.

Module Qz15b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1580 Qz157d Qz1564 Qzd7f Qzd77 Qze8c Qzea4 Qz79a Qze8f Qzde9 Qze93 Qz9cb Qz136 Qz1bd Qz36b Qz2be Qz45e Qza01 Qz12c Qza0 Qz2c1 Qz7ca Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qzd80 Qzebd Qz1593 Qz1578 Qzecc Qz1567 Qz96 Qz956 Qze9e Qz876 Qz79c Qz37d Qz257 Qzd8c Qze13 Qzd79 Qz209 Qzd8a Qz80b Qz819 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz1594 Qz15b4 Qz15af Qzcf0 Qz150d.

Theorem dispatch_catalog_word_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(leaf_table_slot post msg 152 first /\message_warm_handle post child msg) /\
message_tables_owning post bs tx msg fence first owns /\
forall a,system_early_catalog_cells pl bo a ->memory post a=memory s a.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Handles:leaf_table_slot post msg 152 first /\message_warm_handle post child msg).
{ assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
-
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros a FieldA.
pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(withdrawal_catalog_before_forget ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Before)as Scans.
pose proof(ext_code_keeps_catalog_cells input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys (reached_trans _ _ _ _ _ _ Dispatch Visit) TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia) U P Call Cut a FieldA)as Saved.
change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite Saved.
change(memory(state_frame ent)a=memory s a);now rewrite En,Same.
Qed.
End Qz15b5.

Module Qz15b6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz1594 Qz1564 Qzd7f Qzd77 Qz156d Qz1567 Qz1bd Qz96 Qze9e Qz136 Qz36b Qz13fc Qzdea Qze94 Qze98 Qzeb6 Qzeaf Qze9d Qzd7d Qze8f Qzeaa Qz7a1 Qzd5 Qza0 Qz1e3 Qz1d0 Qz1dd Qz1e Qz15 Qzf Qzd Qz1598 Qzd8c Qz80b Qzd80 Qz12c Qz1a0 Qz9b Qz63c Qz209 Qzb Qz2ef.
Open Scope N_scope.
Local Opaque evaluate.

Import Qzed3 Qz136 Qzd9f Qz1e Qz15 Qz7ca Qza14 Qzd78 Qzdfe Qz1a0 Qz9b.
Import Parameters.
Import Qz348 Qz34c Qzeb0 Qz4f8 Qz79a Qze96.
Theorem catalog_words_through_delegation {F}(start en s t:state 64 F)lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns (protect:word 64->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start dispatch_body en ->
reached dispatch_body en after_dispatch_recipient_code s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->has_word s(strlit "msg")msg ->
leaf_table_slot s msg 152 first ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
(forall copied last key stop,reached dispatch_body en dispatch_copy_rest copied ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) ->
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory copied a) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros M0 Base Root Site U P Ev Cells Fr Link Msg First Handle G C Warm Run Time Rest a Protected Low.
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Site))as M.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(Older:memory gate a=memory s a)by(change(memory(state_frame gate)a=memory s a);now rewrite Frame).
pose proof WarmGate as(h0 & os & fs & ws & H0 & A0 & Max & BsEnd & TxEnd & Gap0 & MsgEnd & FEnd & _).
assert(EndTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ Here)as T;rewrite Run,Eval in T;cbn[snd]in T;lia. }
assert(Final:forall arm,reached delegation_guard_tail gate after_delegation_test arm ->
evaluate(after_delegation_test,arm)=(Some(panSem.Return rv),ended) ->memory ended a=memory arm a).
{ intros arm FinalAt FinalRun.
change(w2n h0<=scratchStart)in Max.
refine(final_dispatch_heap_word start en arm ended lower child msg rv a M0 Base U P Root Ev Cells Fr Link
(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here FinalAt)) ltac:(lia) _ _ FinalRun EndTime);
intros Eq;subst a;rewrite frame_slot_offset in Low by(pose proof(w2n_lt h0);lia);lia. }
change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory ended a=memory s a).
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ subst raised;destruct Skip as(Next & Finish);rewrite(Final gate Next Finish);exact Older. }
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz63c.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(head0 & os1 & fs1 & ws1 & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(CopyFrame:memory copied a=memory gate a).
{ unfold heap_ptr_at in H0,Ptr;rewrite H0 in Ptr;injection Ptr as <-;apply Keep;left;lia. }
assert(Write:memory last a=memory gate a).
{ destruct raised.
- change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1(path_mapped _ _ _ _ Mg At)) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory;now rewrite Memory.
- rewrite(Rest copied last hp stop (reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here At))
Tail Key Al Room New Gc Cc FirstCopied WarmHandle a Protected Low);exact CopyFrame. }
assert(Arm:memory arm a=memory gate a)by(change(memory(state_frame arm)a=memory gate a);now rewrite End).
unfold delegation_exit in Back;destruct raised;[subst arm|destruct Back as(Next & Finish);rewrite(Final arm Next Finish)];now rewrite Arm.
Qed.
End Qz15b6.

Module Qz15b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1577 Qz1564 Qzd77 Qz1567 Qzd80 Qzd8c Qza12 Qz9a8 Qz9a9 Qzd7b Qzd79 Qzd78 Qz89e Qzc45 Qz848 Qz84d Qza01 Qz12c Qzb Qza0 Qz1bd Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz1a0 Qz80b Qz819.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1578.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem owned_catalog_mark_transaction_regions ceiling(s t:state 64 F) addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & Words).
split.
2:{ intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem owned_catalog_mark_block_regions ceiling(s t:state 64 F) addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & Words).
split.
2:{ intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qz15b7.

Module Qz15b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1578 Qzd80 Qzd77 Qz9a8 Qza01 Qzdfa Qz9cc Qzd0f Qz2c1 Qza14 Qza0 Qz11 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz158d Qz15b7 Qz819.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem owned_optional_catalog_word ceiling (s t:state 64 F) addr rv base len a:
owns base len ->contained_word base len a ->
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last /\memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t /\memory t a=memory s a.
Proof.
intros Owned Cell M Cat Q Addr Witness Run.
refine(owned_catalog_optional_observer owns (fun u=>CBefore ceiling u /\memory u a=memory s a)
_ _ _ s t addr rv M (conj Cat eq_refl) Q Addr _ Run).
- intros u v Frame [Cu Word];split;[exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
change(memory(state_frame v)a=memory s a);now rewrite Frame.
- intros u v key Mu [Cu Word] Query Key Mark.
destruct(owned_catalog_mark_transaction_regions bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv & Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v key r Mu [Cu Word] Query Key Mark.
destruct(owned_catalog_mark_block_regions bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv & Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v r Here [Cu Word] End Time;destruct(Witness u v r Here Cu End Time)as(Cv & Keep);exact(conj Cv(eq_trans Keep Word)).
Qed.
End OwnedAccountLookup.
End Qz15b8.

Module Qz15b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1578 Qz158d Qz158e Qzd80 Qzecc Qzea5 Qz1564 Qz1559 Qz155b Qz14ff Qz14fd Qz14d4 Qzd77 Qzd7f Qz1532 Qz1508 Qza01 Qz9cc Qz1485 Qz2be Qz26 Qz45e Qz9f8 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qzcf0 Qz15b8 Qz15ab Qzd22 Qzd2e Qz30c Qz1a0 Qzd78 Qz819 Qzd79 Qz11.
Theorem system_owned_optional_word_in_region input ctxt s0 k b out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->contained_word base len a ->w2n pl<=w2n a ->
reached Qz15.entry_call start output_init out ->reached output_init out opt s ->
reached Qz15.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_word bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ en pl target lower D Beacon Pl Sys Target Tsys U P AtW)as(nib0 & N0 & Nlow & Sponge & PlLow).
pose proof Warm as(h0 & os & fs & ws & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Owned)as(_ & _ & Top).
apply(witness_word_kept en last a v (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Visit));[|exact End].
exact(initialized_witness_word input ctxt s0 k en last h0 nib0 a lower v D Visit Hp Hi ltac:(destruct Word;lia) N0 ltac:(lia) ltac:(lia) U P End Ct'). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qz15b9.

Module Qz15ba.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz158f Qz1578 Qz156d Qzafe Qzc41 Qz1487 Qz45f Qz1564 Qzd80 Qzdfd Qzdfe Qzecc Qzd77 Qzd7f Qza01 Qz2be Qz26 Qz45e Qzb1 Qza0 Qza27 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz15b9 Qz9b Qz1a0 Qzcf0 Qzd78 Qz819 Qzd79.
Theorem system_owned_account_word_in_region input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->contained_word base len a ->w2n pl<=w2n a ->
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(system_owned_optional_word_in_region input ctxt s0 k b0 out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a
Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ pose proof Warm as(h0 & os & fs & ws & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Owned)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.



Theorem system_owned_account_word input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->w2n pl<=w2n a ->
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned _ Word Low.
exact(system_owned_account_word_in_region input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low).
Qed.
End Qz15ba.

Module Qz15bb.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1590 Qz1578 Qz1592 Qz1567 Qzebd Qz1564 Qzd80 Qze13 Qzecd Qz79a Qzecc Qzd77 Qza01 Qz2be Qz26 Qz45e Qzc41 Qza27 Qza0 Qz7ca Qz2c1 Qzf Qzd Qz1dd Qz1d0 Qzb Qz1e Qz15 Qz2ef Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Import Qz15ba Qz1150 Qz1580 Qz1493 Qz84f Qzcf0 Qzd78 Qz819 Qzd79.
Theorem system_owned_ext_code_word input ctxt s0 k b0 out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a0 ->w2n pl<=w2n a0 ->
(w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0) ->
reached Qz15.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Beacon Pl Target Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(system_owned_account_word input ctxt s0 k b0 out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0
Cover CellFit BufFit ltac:(lia) D Beacon Pl Target Owned Region Word Low Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(active_code_region_operand code_entry post bs pl rows count bo arr tx log (BuilderKeyBuffer buf) v a0
(path_mapped _ _ _ _ Mo Full) Active Sk ltac:(lia) ltac:(lia) CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qz15bb.

Module Qz15bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzeae Qz1595 Qz1597 Qz1567 Qz156d Qzd80 Qzd8c Qzecc Qzd77 Qz136 Qz1bd Qze98 Qz7a1 Qz1564 Qz1a0 Qz80b Qz819 Qz12c Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qzb Qza0 Qz1e3 Qz2ef.

Open Scope N_scope.
Local Opaque evaluate.

Import Parameters.
Import Qz1598 Qzead Qz99 Qzeab Qz96.
Theorem finished_warming_catalog_words {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (observe:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
forall b len a,observe b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Ranges Run.
set(W:=fun s:state 64 F=>forall b len a,observe b len ->contained_word b len a ->memory s a=memory copied a).
assert(FeeKeep:forall (u v:state 64 F) fee, mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte;split;[|intros b len a Seen Cell;now rewrite Mem].
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
exact(proj2(active_catalog_older_frame_before copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge [Before Saved];split;[|intros b len a Seen Cell;rewrite(FeeKeep s t fee Ms Es Charge a ltac:(pose proof(Ranges b len Seen);destruct Cell;lia));apply Saved with b len;assumption].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(returning_delegation_fee_catalog_before s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write [Before Saved];split.
2:{ intros b len a Seen Cell;specialize(Ranges b len Seen)as(L & Size & Below & Limit).
pose proof Tables as(hp & old1 & fresh1 & warm1 & Ptr & _).
rewrite(warm_message_observes_segment s t child first key bs tx msg fence first owns hp b len Ms Name Es Ss Field Tables Ptr L Size Below Write a Cell);exact(Saved b len a Seen Cell). }
exact(proj2(warm_message_retains_fenced_catalog s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qz15bc.

Module Qz15bd.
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
Import Qzd8c Qzd7d Qzea9 Qze98 Qzeaa Qz918 Qze02 Qzeae Qze9d.
Import Qzeb6 Qzecd Qzebd.
Import Qzebc.
Import Qzd77 Qz36b Qz7a1 Qz4f8 Qz15bb Qz15bc Qz1567 Qz1578 Qzd9f Qz79a Qze9e Qzed3 Qzcf0 Qzd78 Qz136 Qzeb3 Qz12c.
Theorem delegated_return_keeps_word input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=add_interval parent key stop in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
reached Qz15.entry_call start output_init out ->reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch dispatch_copy_rest copied ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_child dispatch child ->handler_frame_cells child ->frame_record child ->gas_cell dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
message_tables_owning copied bs tx msg fence first owns ->withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->
w2n pl<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:leaf_table_slot copied child 168 first)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall (b:word 64) len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0 [-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop parent Al Gap)]).
destruct(finished_warming_catalog_words copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own)) Mc Fr K Ec Slot First Group Catalog (proj1 Query)(proj2 Query) Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(entry_state:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) entry_state)
by(exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) warmed entry_state eq_refl(conj Gw Cw))).
pose proof(system_owned_ext_code_word input ctxt s0 k b0 out sys dispatch entry_state ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)target base len a
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf Early Arr Order D Beacon Pl Target (or_introl(Cover base len(or_introl(or_introl Region)))) Region Word Above Apart Out Sys Scope
(reached_trans _ _ _ _ _ _ At Entry) Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a (memory post_state a) Me Ev Cells Link _ _ post_state _ last0 (reached_trans _ _ _ _ _ _ At Resume) eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(state_frame last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep (n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz15bd.

Module Qz15be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1580 Qz157d Qz1564 Qzd7f Qzd77 Qze8c Qzea4 Qz79a Qze8f Qzde9 Qze93 Qz9cb Qz136 Qz1bd Qz36b Qz2be Qz45e Qza01 Qz12c Qza0 Qz2c1 Qz7ca Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qzd80 Qzebd Qz1593 Qz1578 Qzecc Qz1567 Qz96 Qz956 Qze9e Qz876 Qz79c Qz37d Qz257 Qzd8c Qze13 Qzd79 Qz209 Qzd8a Qz80b Qz819 Qzd7b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz1594 Qz15b4 Qz15af Qzcf0 Qz150d.

Import Qz15b5 Qz15b6 Qz15bd Qz15b0 Qz1580 Qz1493 Qzd9f Qz4f8 Qz45f.
Theorem dispatch_keeps_catalog_words input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz15.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time a Field Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(dispatch_catalog_word_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(reached_return_time _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(state_frame t)a=memory s a);rewrite End;change(memory last a=memory s a).
rewrite <-(Prefix a Field).
refine(catalog_words_through_delegation start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(system_early_catalog_cells pl bo) M (declaration_base _ _ _ D) Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia) _ a Field Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(output_storage_key_binding input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(early_system_cells_outside_scratch pl bs (block_key_address bs) bo PlEnd ltac:(lia) ltac:(lia) ltac:(lia) x F)as(Above & Apart).
destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia) ltac:(lia) F)as(base & len & R & W).
exact(delegated_return_keeps_word input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len x
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W Above Apart ltac:(lia) L Copy).
Qed.
End Qz15be.

Module Qz15bf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzedd Qz2e3 Qz340 Qz3ba Qz3bb Qz5dd Qz312 Qz1d1 Qz96 Qz2c1 Qzdfe Qz1a0 Qz9b Qz209 Qz34c Qz2c4 Qz45f Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15 Qza1 Qza0 Qze0d Qz324 Qz1e3 Qz7ca.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem snapshot_table_heap_frame input ctxt s0 k lower s u hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
globals u=globals s /\table_heap_frame s u hp hp.
Proof.
intros D start U P Site Time Path Ptr Align High.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz15.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
pose proof(path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))as Visits.
split;[exact Gl|constructor].
- exact Ptr.
- unfold heap_ptr_at;now rewrite Gl.
- exact Align.
- exact(conj(N.le_refl _)High).
- now rewrite Gl.
- now rewrite Gl.
- exact(reached_domain _ _ _ _ Visits).
- exact(Qze0d.reached_byte_order _ _ _ _ Visits).
- intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in High;lia.
Qed.
End Qz15bf.

Module Qz15c0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15bf Qz312 Qz1d1 Qz2c1 Qz1573 Qzd8c Qz13fc Qz1567 Qzd80 Qzd7f Qzd77 Qzecc Qzdfe Qz1a0 Qz34c Qz2c4 Qz26 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15 Qza0 Qz1e3 Qz7ca.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem snapshot_launch_owned_catalog input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
globals u=globals s /\
message_tables_owning u bs tx msg fence first owns /\
withdrawal_catalog_before u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(snapshot_table_heap_frame input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl & Frame).
split;[exact Gl|].
exact(owned_catalog_heap_frame s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Gl)).
Qed.
End Qz15c0.

Module Qz15c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzee6 Qz15c0 Qz1574 Qzede Qzda3 Qzd80 Qzd8c Qzeb1 Qz1578 Qz1567 Qzd77 Qz136 Qz377 Qzd9f Qz312 Qz7ca Qza1 Qza0 Qz2c4 Qz200 Qz1e3 Qz26 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem quiet_launch_driver_owned_catalog input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists head last out,
reached process_launch_tail s driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P Site Time Ev Cover Group Catalog Run.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Group)as Narrow.
destruct(launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site Time Ev Narrow Run)as(en & mid & rv & head & last & out & Entry & In & Init & Head & Framed & Drive & End & Tables).
exists head,last,out;split;[exact Head|split;[exact Drive|split;[exact End|]]].
intro Quiet.
destruct(initialized_launch_record input ctxt s0 k lower s child D U P Site Time Ev)
as(rec & Fr & Cur & Floor & Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Entry))as Me.
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty")
D (reached_trans _ _ _ _ _ _ Site Entry) ltac:(cbn;auto))as Empty.
assert(Ev':active_child en child)by(change(active_child(state_frame en)child);now rewrite In).
assert(Cur':FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(state_frame en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(Quiet':quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite In).
assert(Group':message_tables_owning en bs tx msg fence first owns).
{ change(message_tables_owning(state_frame en)bs tx msg fence first owns);now rewrite In. }
pose proof(withdrawal_catalog_before_same_frame s en bs pl rows n bo arr tx log buf cell directory floor _ In Catalog)as Before.
pose proof(quiet_start_retains_owned_catalog en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover
Me Empty Ev' Cur' Fr Floor Gap Quiet' Group' Before Init)as After.
exact(@catalog_message_before_at_frame _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence) mid head Framed After).
Qed.
End Qz15c1.

Module Qz15c2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzedd Qz2e3 Qz340 Qz3ba Qz3bb Qz5dd Qz312 Qz1d1 Qz96 Qz2c1 Qzdfe Qz1a0 Qz9b Qz209 Qz34c Qz2c4 Qz45f Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15 Qza1 Qza0 Qze0d Qz324 Qz1e3 Qz7ca.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem snapshot_older_words input ctxt s0 k lower s u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
globals u=globals s /\forall a,w2n a<scratchStart ->memory u a=memory s a.
Proof.
intros D start U P Site Time Path.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz15.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
split;[exact Gl|];intros a Low;rewrite <-Mt;apply Keep;intro Eq;subst a;rewrite frame_slot_offset in Low by lia;lia.
Qed.
End Qz15c2.

Module Qz15c3.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qzdea Qze94.
Import Qze9e.

Import Qzedd Qzdaa.
Import Qz2d0 Qzee5 Qzede Qzda3 Qz822 Qz312 Qz2c4 Qz376 Qz2d2 Qz377 Qze13 Qzd9f.
Import Qz136 Qz96 Qz956 Qz362.
Theorem launch_driver_older_words input ctxt s0 k lower s t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->

evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\state_frame en=state_frame s /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\state_frame head=state_frame mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P Site Time Ev Run.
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
intros Quiet a Low;change(memory(state_frame head)a=memory s a);change(state_frame head)with(state_frame next);rewrite End.
assert(Empty:empty_word en)by(exact(installed_frame_words input ctxt s0 k Qz15.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty") D (reached_trans _ _ _ _ _ _ Site Ren) ltac:(cbn;auto))).
apply(proj2(quiet_start_table_words en mid child rec rv Ms Empty Ev Cur Fr Gap Quiet Body));split.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I.
destruct(frame_record_room child Fr)as(High & Base);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qz15c3.

Module Qz15c4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c1 Qz15c0 Qzda3 Qz1567 Qzd80 Qzd8c Qzd77 Qz136 Qzd9f Qz7ca Qz312 Qz1d1 Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz2c4 Qz2c1 Qz200 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz15c2 Qz15c3.
Theorem prepared_driver_older_words input ctxt s0 k lower s t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prepared s ->lower<=clock t ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch head last out,caller_path(before_call "frame_start")process_launch_tail launch prepared s /\
reached prepared s process_launch_tail launch /\reached process_launch_tail launch driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message launch child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev Run.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared s) Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(reached_return_time _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(snapshot_older_words input ctxt s0 k lower s launch D U P At ltac:(lia) Path)as(Names & Keep).
assert(Active:active_child launch child)by(unfold active_child;now rewrite Names).
destruct(launch_driver_older_words input ctxt s0 k lower launch launched child D U P (reached_trans _ _ _ _ _ _ At Visit) ltac:(lia) Active Actual)
as(en & mid & rv & head & last & out & Entry & In & Init & Head & From & Drive & End & Saved).
exists launch,head,last,out;split;[exact Path|split;[exact Visit|split;[exact Head|split;[exact Drive|split;[exact(eq_trans Frame End)|]]]]].
intros Q a Bound;exact(eq_trans(Saved Q a Bound)(Keep a Bound)).
Qed.
End Qz15c4.

Module Qz15c5.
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
Lemma snapshot_system_recipient_quiet {F}(post launch:state 64 F) child rec msg target:
code post=guest_table ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->
caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
gas_cell post child 112=panSem.Word msg ->gas_cell post msg 136=panSem.Word(n2w 0) ->
(gas_cell post msg 168=panSem.Word(n2w 1) \/(gas_cell post msg 104=panSem.Word target /\ (memory launch target=memory post target ->installed_index_miss launch target))) ->quiet_system_message launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data);destruct(snapshot_effect _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply frame_slot_offset;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->gas_cell launch msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;apply Heap;rewrite frame_slot_offset by lia;lia. }
assert(L:gas_cell launch child 112=panSem.Word msg).
{ unfold gas_cell;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia]. }
destruct Choices as[Dis|(Code & Test)].
- destruct(gas_cell launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qz15c5.

Module Qz15c6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz158b.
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
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz150d Qz1564 Qzd80 Qzd7f Qzd77 Qzd9b Qzde0 Qzdde Qze8c Qze13 Qze8a Qz7b0 Qz350 Qz348 Qz2c4 Qz4b2 Qz7b5 Qz34d Qzc41 Qz197 Qz45e Qz2be Qz7ca Qz2c1 Qza0 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz26 Qz45f Qz12c Qzdfe Qz96 Qz1d6 Qza14 Qz1567 Qz1bd.
Import Qz1583.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Theorem preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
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
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,state_frame mid=state_frame tailfin /\state_frame before=state_frame returned /\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:gas_cell after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target /\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr & Low & High & To & _);rewrite TargetAtChild in To;injection To as <-;auto. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop;split;[exact JournalName|].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(system_prepare_dispatch_with_outcome after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised & dispatch & ended & val & finish & (Dispatch & Eval & End & Journal & Ev & Field & Recipients & W & Group & Gr & Catalog & FirstDispatch & FinishChild & JournalStable & (depth & Prep & Depth & DepthData & DepthDispatch & DispatchFrame)) & RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(prepared_owned_catalog_after_child after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip (proj1(proj2 Layout)) Ma eq_refl eq_refl Wa Ca)
as(launch & AtLaunch & LaunchRun & ActiveChild & Tables & Bound & Memory).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & Flag & _).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->dispatch_order dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(reached_return_time _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(opened_slot_order_at_dispatch start after depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))
ltac:(lia) Layout Depth DepthData DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168 (N.le_refl _))as SlotOrder.
destruct(system_dispatch_recipient_owned_catalog input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out (reached_trans _ _ _ _ _ _ After Dispatch) Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout) Ev Field Recipients W SlotOrder Order ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog (FirstDispatch(FirstChild First)) U P Eval DispatchTime)
as(post & end_ & code_value & Post & Continue & Return & Message & Code & New & NewCatalog & FirstPost & HandlePost & WarmPost).
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
pose proof(dispatch_catalog_through_delegation_copy post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message (proj1 Layout) HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(normal_system_dispatch_owned_catalog input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia) ltac:(lia) Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut) DispatchTime (proj1 Layout) Ev Field Eval Return Cover Copy)as(Tables & Final).
assert(TablesFinish:message_tables_owning finish bs tx msg fence first owns).
{ change(message_tables_owning(state_frame finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(withdrawal_catalog_before_same_frame ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(state_frame finish));rewrite End;exact(mapped_preserved _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain & _ & Byte & _).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(state_frame finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(reached_domain _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(state_frame finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(Qz63c.reached_byte_order _ _ _ _ Dispatch). }
destruct(prepared_owned_catalog_after_child after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch & AtLaunch & LaunchRun & ActiveChild & LaunchTables & LaunchCatalog & Memory).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md (proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(narrow_message_tables dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:leaf_table_slot dispatch child 112 msg).
{ split;[exact(scalar_frame_access dispatch child 112 Md (proj1 Layout) ltac:(lia) eq_refl)|exact Field]. }
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval)
as(ChildPtr & Transfer & CodeField).
assert(SameOperand:gas_cell dispatch msg 104=gas_cell after msg 24).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & _).
unfold gas_cell in *.
rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr & _ & _ & _ & _ & _ & Flag & _).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite <-SameOperand]]. }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:gas_cell dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first target D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval Target DispatchTarget)as Operand.
unfold gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intro Exn;subst raised.
destruct(exceptional_delegation_owned_catalog post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as(Tables & Bound).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler & done_ & H & HandlerFrame & Handler & EndTail & Names & Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:message_tables_owning handler bs tx msg fence first owns).
{ change(message_tables_owning(state_frame handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(withdrawal_catalog_before_same_frame end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:active_child handler child)
by(change(active_child(state_frame handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(reached_return_time _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(matched_handler_owned_catalog start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child) owns Cover M (declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout) HandlerChild HandlerMsg (Snap JournalStable) HandlerGroup HandlerCatalog Handler)
as(AfterHandler & AfterCatalog).
split.
- change(message_tables_owning(state_frame tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- exact(withdrawal_catalog_before_same_frame done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog). }
exists raised,dispatch,ended,val,finish,post,end_,code_value;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj Copy(conj Finished Exceptional)).
Qed.
End Qz15c6.

Module Qz15c7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz158b.
Import Qz15c6.
Theorem returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
destruct(preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result) & Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop.
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj _ Cases))))))))))))))).
intro Layout.
destruct(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell dir msg fence first floor _ (w2n fence) tailfin mid Mid Layout)as(Tables & Catalog).
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell dir msg fence first floor _ (w2n fence) returned before Frame(Result Tables Catalog)).
Qed.
End Qz15c7.

Module Qz15c8.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import Qz1159 Qz34e Qz341 Qz248 Qz310 Qz342 Qz15 Qz2c4 Qzf Qzd Qz1d0 Qz1dd.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Example system_prepared_parent_ok:excludes_site(disallowed_parent prepared_mark(immediate_mark prepared_mark))(fun _=>true)body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_system_preparation_succeeded {F}(sys entry ready:state 64 F):
code sys=guest_table ->reached body sys preparation entry ->reached body sys prepared ready ->
evaluate(preparation,entry)=(None,ready).
Proof.
intros C At Next.
destruct(proj1 preparation_origins)as((D & T) & Only & _).
destruct(reached_incoming prepared_mark _ _ D T body sys ready prepared C system_prepared_parent_ok eq_refl Next eq_refl)
as(p & u & Parent & Child & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Parent Matched)as In.
assert(G:guest_sites(immediate_mark prepared_mark)body=[after_open_site]).
{ change(guest_sites(immediate_mark prepared_mark)Qz15.entry_call=[after_open_site]);exact Only. }
rewrite G in In;destruct In as[<-|[]].
assert(H:reached body sys preparation u)by(eapply reached_child;[exact Parent|apply seq_left_run]).
assert(entry=u)by(exact(unique_system_preparation sys entry u C At H));subst entry.
unfold after_open_site in Child;inversion Child;subst;assumption.
Qed.
End Qz15c8.

Module Qz15c9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c1 Qz15c0 Qzda3 Qz1567 Qzd80 Qzd8c Qzd77 Qz136 Qzd9f Qz7ca Qz312 Qz1d1 Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz2c4 Qz2c1 Qz200 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz15c2 Qz15c3.
Import Qz15c4 Qz15c5 Qzede Qz114c Qz7b0 Qz30c Qzcf0 Qzb Qz956 Qz136 Qzd9f Qz12c Qz45f.
Theorem first_beacon_prepared_driver_words input ctxt s0 k b sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
state_frame sys=state_frame b ->has_word sys(strlit "target")target ->
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock t ->active_child s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
gas_cell s child 112=Word msg ->gas_cell s msg 136=Word(n2w 0) ->
(gas_cell s msg 168=Word(n2w 1) \/gas_cell s msg 104=Word target) ->
(gas_cell s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\(exists u,caller_path(before_call "frame_start")process_launch_tail u prepared s /\quiet_system_message u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Beacon Enter Frame Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Beacon Enter)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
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
exact(first_beacon_operand_frame input ctxt s0 k sys lower target b D Beacon Enter Frame Target
ltac:(pose proof(path_clock_bound _ _ _ _ Scope);lia) U P process_launch_tail launch Lroot (eq_trans Held Saved)). }
destruct(frame_record_room child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj (ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qz15c9.

Module Qz15ca.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c1 Qz15c0 Qzda3 Qz1567 Qzd80 Qzd8c Qzd77 Qz136 Qzd9f Qz7ca Qz312 Qz1d1 Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz2c4 Qz2c1 Qz200 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem prepared_owned_catalog_driver input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prepared s ->lower<=clock t ->active_child s child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch launched head last out,
reached prepared s process_launch_tail launch /\
caller_path(before_call "frame_start") process_launch_tail launch prepared s /\
globals launch=globals s /\lower<=clock launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
state_frame t=state_frame last /\
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
active_child launch child /\message_tables_owning launch bs tx msg fence first owns /\
(quiet_system_message launch child ->
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P At Time Ev Cover Group Catalog Run.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared s) Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(reached_return_time _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(snapshot_launch_owned_catalog input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P At ltac:(lia) Path Cover Group Catalog)as(Names & Tables & Before).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:active_child launch child)by(unfold active_child;now rewrite Names).
destruct(quiet_launch_driver_owned_catalog input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P (reached_trans _ _ _ _ _ _ At Visit) ltac:(lia) Active Cover Tables Before Actual)
as(head & last & out & Head & Drive & End & Preserve).
exists launch,launched,head,last,out;split;[exact Visit|split;[exact Path|split;[exact Names|split;[exact LaunchTime|]]]].
exact(conj Actual(conj(eq_trans Frame End)(conj Head(conj Drive(conj Active(conj Tables Preserve)))))).
Qed.
End Qz15ca.

Module Qz15cb.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Qz1d1 Qz1d0.
Local Opaque evaluate.

Lemma caller_path_deterministic {F} mark target (x y:state 64 F) p s:
caller_path mark target x p s ->caller_path mark target y p s ->x=y.
Proof.
intros Path;revert y.
induction Path as[Hit|k sh e q s v Miss Arg Shape Next IH|a b s mid Miss Prefix Next IH|
k sh f args q s pc ls rt v mid Miss Entry Body Binding ReturnShape Next IH];
intros y Other;inversion Other;subst;try congruence.
- match goal with K:caller_path mark target y q (set_var k ?w s) |- _ =>
assert(w=v)by congruence;subst;exact(IH y K)
end.
- match goal with K:caller_path mark target y b ?end_ |- _ =>
assert(end_=mid)by congruence;subst;exact(IH y K)
end.
- destruct Entry as(vs & Args & Lookup & Clock).
match goal with E:entry_call s f args ?pc' ?ls' ?rt' |- _ =>
destruct E as(vs' & Args' & Lookup' & Clock');
assert(vs'=vs)by congruence;subst vs';
assert(pc'=pc)by congruence;assert(ls'=ls)by congruence;subst
end.
match goal with K:caller_path mark target y q (set_var k ?w (set_locals (locals s) ?end_)) |- _ =>
assert(w=v)by congruence;assert(end_=mid)by congruence;subst;exact(IH y K)
end.
Qed.
End Qz15cb.

Module Qz15cc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c1 Qz15c0 Qzda3 Qz1567 Qzd80 Qzd8c Qzd77 Qz136 Qzd9f Qz7ca Qz312 Qz1d1 Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz2c4 Qz2c1 Qz200 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz15c2 Qz15c3.
Import Qz15c4 Qz15c5 Qzede Qz114c Qz7b0 Qz30c Qzcf0 Qzb Qz956 Qz136 Qzd9f Qz12c Qz45f.
Import Qz15c7 Qz15c8 Qz15c9 Qz1159 Qz150d Qz2be Qz348 Qz34c Qzedc Qzedb Qzed1 Qz159d Qzd80 Qz1a0 Qz15ca Qz15cb Qz1237 Qz1567.
Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem actual_beacon_prepared_driver_launch input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qzd7d.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(before_call "frame_start")process_launch_tail u prepared ready /\quiet_system_message u child.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Beacon Enter))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qzd7d.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qzd77.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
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
destruct(first_beacon_prepared_driver_words input ctxt s0 k b sys ready t child lower msg target D Beacon Enter Frame Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia) ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:unpaired_releases_from Qz15.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz15.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Enter Scope))as Global.
set(owns:=Qzd7d.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(caller_path_deterministic _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(unique_system_driver sys actual head C (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qz15cc.

Module Qz15cd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c1 Qz15c0 Qzda3 Qz1567 Qzd80 Qzd8c Qzd77 Qz136 Qzd9f Qz7ca Qz312 Qz1d1 Qzdaa Qz1e3 Qza0 Qza1 Qza14 Qz2c4 Qz2c1 Qz200 Qzf Qzd Qz1dd Qz1d0 Qz1e Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz15c2 Qz15c3.
Import Qz15c4 Qz15c5 Qzede Qz114c Qz7b0 Qz30c Qzcf0 Qzb Qz956 Qz136 Qzd9f Qz12c Qz45f.
Import Qz15c7 Qz15c8 Qz15c9 Qz1159 Qz150d Qz2be Qz348 Qz34c Qzedc Qzedb Qzed1 Qz159d Qzd80 Qz1a0 Qz15ca Qz15cb Qz1237 Qz1567.
Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz15cc.
Theorem actual_beacon_prepared_driver_words input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qzd7d.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\forall a,w2n a<scratchStart ->memory head a=memory ready a.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(actual_beacon_prepared_driver_launch input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(head & last & ret & Head & Drive & End & Catalog & Words & Launch).
exists head,last,ret;exact(conj Head(conj Drive(conj End(conj Catalog Words)))).
Qed.
End Qz15cd.

Module Qz15ce.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz15a4 Qzdde Qz45e Qze13 Qza14.
Import Qz15a5 Qz136 Qz15a1 Qzd9f Qze16 Qz3ba Qz9b.
Import Qz15a6 Qz30c Qz15be Qz15af Qzcf0 Qz1580 Qz1493 Qz15ab.
Theorem child_catalog_words_from_execution input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell(system_early_catalog_cells pl bo).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell _
D Root U P Prepared _).
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
exact(dispatch_keeps_catalog_words input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out (reached_trans _ _ _ _ _ _ Sys Path) Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia) ltac:(lia) Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut).
Qed.
End Qz15ce.

Module Qz15cf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1586 Qz158a Qz158c Qz1594 Qz150d Qz1564 Qzd7f Qzd77 Qze8c Qz9f5 Qz34c Qz79a Qze8f Qzed1 Qzedc Qzedb Qz115f Qz12c Qz36b Qz4f8 Qz7b0 Qz348 Qz2c4 Qze13 Qz2be Qz7ca Qz2c1 Qza0 Qza14 Qz26 Qzb Qzf Qzd Qz1d0 Qz1dd Qz1e Qz15 Qz2ef Qz1e3 Qz159c Qz159d Qz159e Qz15a2 Qzd9f Qz45f Qz209 Qz63c Qzd80 Qzd8c Qzd7d Qz1578 Qzeb1 Qz1599 Qz1567 Qz1bd Qze9e Qzed0 Qz876 Qz956 Qz96.
Import Qz1583.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz15a4 Qzdde Qz45e Qze13 Qza14.
Import Qz15a5 Qz136 Qz15a1 Qzd9f Qze16 Qz3ba Qz9b.
Import Qz15a6 Qz30c Qz15be Qz15af Qzcf0 Qz1580 Qz1493 Qz15ab.
Import Qz15cd Qz15ce Qzecc Qz200 Qz206.
Import Qz1568 Qzf20.
Definition runtime_catalog_message {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):=
runtime_tables_owning s bs tx msg fence first owns /\runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence).


Import Qz14f9 Qzd8d Qza12 Qzd81.
Lemma reusable_rows_same_frame {F}(s t:state 64 F)hp owns rows:
state_frame t=state_frame s ->reusable_instance_group s hp owns rows ->reusable_instance_group t hp owns rows.
Proof.
intros Frame [All Peers];split;[|exact Peers].
intros r I;destruct(All r I)as((Base & Width & Wide & Content) & Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Wide|]]]|exact Apart].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl
(f_equal (@memaddrs 64 F) Frame)(f_equal (@be 64 F) Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a) Frame).
Qed.
Lemma runtime_catalog_message_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
state_frame t=state_frame s ->
runtime_catalog_message bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_catalog_message bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros Frame [Tables (hp & segments & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads)].
split.
- destruct Tables as(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t h owns _ Frame Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 17 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t hp _ _ Frame Group).
all:try exact(catalog_directory_same_frame s t hp dir segments records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz15cf.

Module Qz15d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Lemma bound_reusable_rows_unique {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s hp r) ->(forall r,List.In r ys ->reusable_instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(Rx r (or_introl eq_refl))
(Ry peer (or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Theorem runtime_recovers_prior_withdrawal_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
block_payload_words s pl rows n bs ->(exists idx,journal_output_state s bo arr idx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
w2n arr+128<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros (hp & os & fs & ws & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds)
(top & parts & records & zones & old & fresh & r & H' & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Payload Journal Log Buf Al Lo End Before KeyEnd.
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
assert(Ident:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(Rold:forall q,List.In q old ->instance_ready s hp q).
{ intros q I;exact(Strong q(in_or_app _ _ _(or_introl I))(or_introl I)). }
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+ split.
* intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(_ & Away).
split;[exact(Rold x I)|intros b k p m R S;exact(Away b k p m (or_introl R) S)].
* intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+ split;[rewrite !map_app in Unique;exact(NoDup_app_remove_r _ _(NoDup_app_remove_r _ _ Unique))|split;[intros b k R;exact(Bounds b k(or_introl(or_introl R)))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes [Prefix|[(-> & ->)|(peer & In & Segment)]] Piece.
* exact(Apart b len p bytes (or_introl Prefix)Piece).
* pose proof(proj2(instance_span s hp r p bytes Ready Piece));right;lia.
* apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+ split.
* intros items Bind All;assert(items=old)by(exact(bound_instance_list_unique s hp hp bs _ items old Bind B All Rold)).
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
* intros q K Q;rewrite Name in K;injection K as Eq.
assert(r=q)by(exact(reusable_address_unique s hp hp r q(fresh_instance_is_reusable s hp r Ready)(fresh_instance_is_reusable s hp q Q)Eq));now subst.
+ destruct Regions as(BlockRegion & _ & Cell & K & S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj BlockRegion(conj Cell(conj K S))))))).
Qed.
End Qz15d0.

Module Qz15d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd80.
Import Qz1bd Qz45e Qza0c Qz3c6 Qza07 Qz84d Qzd39 Qzd6c Qzd69 Qz12c Qz96 Qze13.
Import Qz84f Qz15d0 Qz1583 Qz1568 Qzd81.
Lemma lookup_mixed_catalog_row {F}(s:state 64 F)bs rows members spec:
List.Forall2(represents_block_row s bs)rows members ->List.In spec rows ->
exists r,List.In r members /\represents_block_row s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item & I & R);exists item;split;[now right|exact R].
Qed.
Theorem runtime_group_journal_read_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp cell dir floor ceiling:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->heap_ptr_at s hp ->
w2n sponge_frontier<=w2n bs ->
(forall b k,journal_output_regions(block_key_address bs)log bo arr b k ->segment_apart b k bs 80) ->
exists tab,owned_block_read_layout s hp bs tab(journal_output_regions(block_key_address bs)log bo arr).
Proof.
intros B(top & parts & records & zones & old & fresh & index & Ptr & D & Bl & Tr & Gr & Strong & Rest) Hp Floor Sep.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(lookup_mixed_catalog_row s bs _ _ account_index_table Bl (ltac:(apply in_or_app;right;now left)))
as(r & In & Slot & Width & Stride).
change(table_bytes r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(_ & Apart).
pose proof(Strong r(in_or_app _ _ _(or_introl In))(or_introl In))as Ready.
assert(Shape:r=address_table(table_address r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(table_address r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(table_address r)88 (or_introl (or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))) Head)as S.
unfold segment_apart in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(table_address r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(address_instance_as_table s hp (table_address r)(table_arrays_at r)).
- now rewrite <-Shape.
- rewrite <-Shape;intros b k p m R S;exact(Apart b k p m (or_introl(or_intror(or_intror(or_intror(or_introl R))))) S).
Qed.

Theorem reusable_system_catalog_after_return {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx ceiling msg fence first:
system_builder_geometry en bs tx arr buf floor ->
journal_output_state en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
output_fields t bo(w2n arr+128)[(56,arr);(64,idx)] ->
block_payload_words t pl rows n bs ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)msg fence first ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros [Buf Order KeyEnd Base Align High Floor]
(h & key & l & owner & old & H & K & L & Cap & Low & Before & End & Gap & Out & Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as <-;rewrite J in L;injection L as <-.
destruct Read as(B & _ & Sponge & _ & _ & Apart & _);rewrite Bs in B;injection B as <-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(runtime_recovers_prior_withdrawal_catalog t bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & Bt & _).
destruct(runtime_group_journal_read_layout t bs pl rows n bo arr tx log buf hp cell directory floor ceiling Bt Scan Hp Sponge Apart)as(tab & R).
exists idx,hp,(block_key_address bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Qz15d1.

Module Qz15d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz7b1 Qzf20 Qz15d1 Qze70 Qzc45 Qz89e Qz848 Qza12 Qz1bd Qz1e3 Qza0 Qz1e Qzd Qzf Qz1dd Qz1d0 Qzb Qz9b Qz12c Qz1a0 Qzd81.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem runtime_builder_write_counts {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
exists hp account storage ac sc,heap_ptr_at s hp /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
leaf_table_slot s tx 16(table_address account) /\leaf_table_slot s tx 32(table_address storage) /\
reusable_instance_ready s hp account /\reusable_instance_ready s hp storage /\
leaf_table_slot s(table_address account)24 ac /\leaf_table_slot s(table_address storage)24 sc.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & G & _).
destruct(lookup_mixed_catalog_row s tx _ _ (Build_record_table 16 20 24 32) Bind ltac:(cbn[tx_rows List.In];tauto))as(a & Ia & SlotA & _).
destruct(lookup_mixed_catalog_row s tx _ _ (Build_record_table 32 20 24 8) Bind ltac:(cbn[tx_rows List.In];tauto))as(d & Id & SlotD & _).
assert(Ready:forall r,List.In r fresh ->reusable_instance_ready s hp r).
{ intros r I;apply(proj1(proj1 G r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
exists hp,a,d;eexists;eexists;exact(conj Ptr(conj Ts(conj SlotA(conj SlotD(conj(Ready a Ia)(conj(Ready d Id)
(conj(ready_count_word s hp a(Ready a Ia))(ready_count_word s hp d(Ready d Id))))))))).
Qed.
End Qz15d2.

Module Qz15d3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition growing_runtime_catalog {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes(s:state 64 F):=
runtime_tables_owning s bs tx msg fence first owns /\runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Lemma growing_runtime_catalog_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes:
state_frame t=state_frame s ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes t.
Proof.
intros Frame [Tables (hp & segments & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & DirAway & IndexAway)].
split.
- destruct Tables as(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t h owns _ Frame Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 18 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t hp _ _ Frame Group).
all:try exact(catalog_directory_same_frame s t hp dir segments records zones Frame Dir).
all:try(intros b len Piece;apply DirAway;eapply directory_read_piece_origin;[exact Dir|intros p k Q a V;exact(f_equal(fun st=>memory st a)Frame)|exact Piece]).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz15d3.

Module Qz15d4.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qz1503 Qz80b Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz15.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:List.NoDup(map table_address(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition group_union_state_with_origin (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
instance_group s h owns(pre++replace_arrays dst a::post) /\
(replace_arrays dst a=dst \/ w2n hp<=w2n(array_keys a)) /\
forall b n x,other_segments owns(pre++post)b n ->contained_word b n x ->memory s x=memory start x.
Lemma group_union_setter_with_origin s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->group_union_state_with_origin(state_frame s) ->group_union_state_with_origin(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Group & Origin & Same).
change(instance_group s h owns(pre++replace_arrays dst a::post))in Group.
assert(Inside:List.In src(pre++replace_arrays dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map table_address(pre++replace_arrays dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
assert(Older:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h).
{ intros b n O;specialize(Bounds b n O);lia. }
assert(KeyWords:forall x,query_words key(table_bytes(replace_arrays dst a))x ->
exists b n,other_segments owns(pre++post)b n /\contained_word b n x).
{ change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width.
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell]. }
assert(KeyFit:w2n key+table_bytes(replace_arrays dst a)<=dimword 64).
{ change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit. }
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(set_group_member s t h owns pre (replace_arrays dst a)post key value rv Group ND Older KeyWords KeyFit
H A Hi Ms T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
pose proof(group_member_array_origin s t h stop owns pre (replace_arrays dst a)post new key value rv
Group ND Older KeyWords KeyFit H A Hi Ms T K V Run Kept)as Provenance.
change(replace_arrays dst new=replace_arrays dst a \/w2n h<=w2n(array_keys new))in Provenance.
assert(NewOrigin:replace_arrays dst new=dst \/w2n hp<=w2n(array_keys new)).
{ destruct Provenance as[Unchanged|Fresh];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite Unchanged|].
right;apply(f_equal table_arrays_at)in Unchanged;change(new=a)in Unchanged;now rewrite Unchanged. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|split;[exact NewOrigin|]]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem group_union_returns_with_origin t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_group start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->group_union_state_with_origin t.
Proof.
intros H A Hi G Run;apply(union_iteration_return start group_union_state_with_origin (path_code _ _ (proj1 M) _ _ Root) group_union_setter_with_origin t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|split;[left;destruct dst;reflexivity|intros;reflexivity]]]]].
Qed.
End Union.
End Qz15d4.

Module Qz15d5.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_names:=Eval vm_compute in call_closure 5000 [] [strlit "htab_union_into"].
Definition union_member(f:funname):=existsb(fun g=>bool_decide(g=f))union_names.
Example direct_union_globals:forallb(fun key=>forallb(Qz257.entry_ok key union_member)(functions guestAst) &&
keeps_key key union_member union_body)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma direct_union_global_frame {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
forall key,List.In key [strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key In;pose proof direct_union_globals as All;rewrite forallb_forall in All;specialize(All key In).
apply Bool.andb_true_iff in All as[Closed Stable];exact(run_keeps_key _ _ Closed (_,s) C Stable _ _ Run).
Qed.

Theorem active_group_union {F}(initial s t:state 64 F) bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached Qz15.entry_call initial union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros owns M At (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes D S Dst Src Run.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(group_union_returns initial s hp owns pre item (post++fresh) other M At ltac:(congruence) ltac:(congruence) Peer
ltac:(congruence) Unique Bounds t ret H Al Limit Group Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec & <- & Member).
destruct(row_binding_member s tx _ _ spec Tx Member)as(xs & peer & ys & Seq & ((_ & Slot) & _)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments peer(table_address peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(instance_span s hp peer _ _ (proj1(proj1 Group peer Inside)) Seg))as B.
unfold gas_cell;apply(Keep (table_address peer)88);[right;exists peer;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(direct_union_global_frame s t ret(path_code _ _ (proj1 M) _ _ At) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item (post++fresh) a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qz15d5.

Module Qz15d6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15d4 Qzd7a Qza12 Qza0c Qz819 Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz9b Qz2ef Qz1e3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_union_into).

Example union_preserves_directory_name:
forallb(Qz257.entry_ok (strlit "bal_accounts") union_member)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") union_member body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem group_union_preserves_directory {F}(initial s t:state 64 F)hp owns pre dst post src directory segments records zones rv:
mapped initial ->reached Qz15.entry_call initial body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(pre++post) ->table_bytes src=table_bytes dst ->List.NoDup(map table_address(pre++dst::post)) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp owns(pre++dst::post) ->
(forall r,List.In r(pre++dst::post) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_group t top owns(pre++replace_arrays dst arrays::post) /\
(forall r,List.In r(pre++replace_arrays dst arrays::post) ->catalog_separates_table more records zones r) /\
(forall b len a,other_segments owns(pre++post)b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:instance_group s hp protected(pre++dst::post)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(group_union_returns_with_origin initial s hp protected pre dst post src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit WithDirectory Run)as(top & arrays & Ptr & A & Span & Final & Origin & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name) _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[|split]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r In;pose proof(proj1(proj1 Final r In))as Ready.
apply in_app_or in In as[Earlier|[<-|Later]].
* exact(catalog_relocated_table s t hp top directory segments records zones r r Dir
(Sep r(in_or_app _ _ _ (or_introl Earlier)))Ready eq_refl (or_introl eq_refl)).
* exact(catalog_relocated_table s t hp top directory segments records zones dst (replace_arrays dst arrays)Dir
(Sep dst ltac:(apply in_or_app;right;left;reflexivity))Ready eq_refl Origin).
* exact(catalog_relocated_table s t hp top directory segments records zones r r Dir
(Sep r ltac:(apply in_or_app;right;right;exact Later))Ready eq_refl (or_introl eq_refl)).
+ intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz15d6.

Module Qz15d7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qza12 Qzd81 Qzd8d Qza0c Qz1502 Qza11 Qz145a Qzdff Qz80b Qz80c Qz819 Qz1a0 Qz1d0 Qz12c Qz9b Qz1bd Qz1e3 Qza0 Qz1e Qz15 Qzf Qzd Qzb Qz3c6.
Open Scope N_scope.
Theorem insert_block_row_with_reusable_peers {F}(s t:state 64 F)hp owns r rows key value ret:
instance_ready s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\instance_ready t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Base & Width & Wide & Rep)(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
destruct(insert_table_contents s t hp (table_address r)(table_bytes r)(table_stride r)(table_lanes r)(table_arrays_at r)(other_segments owns rows) key value ret
Rep (proj1(apart_as_segments _ _)Full) Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=replace_arrays r a).
assert(Apart:apart_from(other_segments owns rows)fresh)by(apply(proj2(apart_as_segments _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Strong:instance_ready t stop fresh)by(exact(conj Base(conj Width(conj Wide New)))).
pose proof(setter_array_origin s t hp stop r fresh (other_segments owns rows) key value ret (conj Base(conj Width(conj Wide Rep))) Strong eq_refl Full Safe Query Fit H Ah Hi M T K V Run)as Origin.
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(fresh_instance_is_reusable t stop fresh Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qz15d7.

Module Qz15d8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Parameters.
Import Qz81d Qz81c Qzd81 Qza0f Qza12 Qz1c0 Qz80b Qz197 Qz1bd Qz96 Qz9b Qz19a Qz819 Qza0c Qz12c Qzb.
Open Scope N_scope.
Theorem ordered_source_view {F} (s:state 64 F) src keys nodes ord size stride lanes cap pos
(owns:word 64 -> N ->Prop):
insertion_table_layout s src keys nodes ord pos size stride cap ->
(forall i,w2n i<w2n pos ->exists leaf,memory s(order_slot ord i)=Word leaf /\w2n leaf<=cap) ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys ((cap+1)*stride) ->owns ord ((cap+1)*8) ->
source_view src size owns s.
Proof.
intros Lay Rows Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
change(w2n heap_limit) with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s src off v ->leaf_table_slot t src off v).
{ intros off v B [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same src 88 _ Header);[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In) as(leaf & Read & Valid).
exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord ((cap+1)*8) _ OrdArray);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i) at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by
(change(dimword 64) with 18446744073709551616;lia);lia.
- destruct(row_query_segment keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64) with 18446744073709551616;lia)) as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.

Theorem reusable_group_member_source_view {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->source_view(table_address r)(table_bytes r)(instance_segments r)s.
Proof.
destruct r as[src size lanes [ks ns ord half]].
intros(_ & _ & _ & _ & Al & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & Nx & Live & Shape).
apply(ordered_source_view s src ks ns ord size (8*lanes) lanes (2*half) pos _ Lay);[|exact Al|reflexivity|left;auto|right;left;auto|right;right;right;auto].
intros i I;destruct Shape as[(-> & _)|(_ & root & tag & Index & _)].
- change(w2n i<0)in I;lia.
- destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows i I)as(leaf & Read & L);exists leaf;split;[exact Read|exact(N.le_trans _ _ _ (N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))].
Qed.
End Qz15d8.

Module Qz15d9.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15d7 Qz15d8 Qzd81 Qz15cf.
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz15.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:forall q,List.In q rows ->table_address dst<>table_address q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition block_union_state (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
(replace_arrays dst a=dst \/w2n hp<=w2n(array_keys a)) /\instance_ready s h (replace_arrays dst a) /\reusable_instance_group s h owns(replace_arrays dst a::rows) /\
forall b n x,other_segments owns rows b n ->contained_word b n x ->memory s x=memory start x.
Lemma block_union_setter s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->block_union_state(state_frame s) ->block_union_state(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Origin & Strong & Group & Same).
apply(reusable_rows_same_frame (state_frame s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src (or_intror Peer)))as Ready.
pose proof(reusable_group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
destruct(insert_block_row_with_reusable_peers s t h owns (replace_arrays dst a)rows key value rv Strong Group Unique
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit)
H A Hi (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) T K V Run)as(stop & new & P & Al & Span & Provenance & NewReady & Kept & Keep).
assert(NewOrigin:replace_arrays dst new=dst \/w2n hp<=w2n(array_keys new)).
{ change(replace_arrays dst new=replace_arrays dst a \/w2n h<=w2n(array_keys new))in Provenance.
destruct Provenance as[E|Above];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite E|right;apply(f_equal table_arrays_at)in E;change(new=a)in E;now rewrite E]. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact NewOrigin|split;[exact NewReady|split;[|]]]]]].
- exact(reusable_rows_same_frame t (state_frame t)stop owns _ eq_refl Kept).
-
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem block_union_returns t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready start hp dst ->reusable_instance_group start hp owns(dst::rows) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->block_union_state t.
Proof.
intros H A Hi Strong G Run.
assert(Seed:block_union_state(state_frame start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(reusable_rows_same_frame start (state_frame start) hp owns _ eq_refl G). }
destruct(union_iteration_return start block_union_state (path_code _ _ (proj1 M) _ _ Root) block_union_setter t rv Run Seed)
as(top & arr & Ptr & Al & Span & Origin & Ready & Group & Same).
exists top,arr;exact(conj Ptr(conj Al(conj Span(conj Origin(conj Ready(conj(reusable_rows_same_frame (state_frame t)t top owns _ eq_refl Group)Same)))))).
Qed.
End Union.
End Qz15d9.

Module Qz15da.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15d7 Qz15d8 Qzd81 Qz15cf.
Import Qz15d9.
Lemma reusable_rows_by_membership {F}(s:state 64 F)hp owns (xs ys:list table_instance):
(forall r,List.In r ys ->List.In r xs) ->reusable_instance_group s hp owns xs ->reusable_instance_group s hp owns ys.
Proof.
intros Included (Rows & Pairs);split;[intros r I;exact(Rows r(Included r I))|].
intros r q Ir Iq Ne;exact(Pairs r q(Included r Ir)(Included q Iq)Ne).
Qed.
Theorem mixed_ordered_union {F}(initial s t:state 64 F)hp owns pre dst post src rv:
mapped initial ->reached Qz15.entry_call initial union_body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(pre++post) ->table_bytes src=table_bytes dst ->List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
instance_ready t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M R S D Src Width ND Bounds H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(block_union_returns initial s hp owns dst (pre++post) src M R S D Src Width Ne Bounds t rv H Al Max Ready Group Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz15da.

Module Qz15db.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Theorem bound_block_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz15.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros owns M At (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin Tin Width D S ArgD ArgS Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & source & after & Fresh & ((_ & Sptr) & Sw & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
destruct(mixed_ordered_union initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)
Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(direct_union_global_frame s t ret(path_code _ _ (proj1 M) _ _ At) Run)as Gl.
exists top,(pre++replace_arrays target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[left;left;left;left;auto|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[left;left;right;auto|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[left;right;auto|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++replace_arrays target arrays::post)++fresh)++warm=pre++replace_arrays target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz15db.

Module Qz15dc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15d4 Qzd7a Qza12 Qza0c Qz819 Qz14fe Qz14fd Qz1507 Qz14d4 Qz1505 Qz152a Qz14eb Qz1445 Qz143e Qz15d5 Qz257 Qz1e Qz15 Qzf Qzd Qz1d0 Qz1dd Qzb Qz1a0 Qz9b Qz2ef Qz1e3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_union_into).

Import Qz15d6 Qz15d9 Qzd81.
Theorem mixed_union_preserves_directory {F}(initial s t:state 64 F)hp owns dst rows src directory segments records zones rv:
mapped initial ->reached Qz15.entry_call initial body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src rows ->table_bytes src=table_bytes dst ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_ready s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_ready t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(block_union_returns initial s hp protected dst rows src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit Strong WithDirectory Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name) _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_table s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))NewStrong eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz15dc.

Module Qz15dd.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Example union_preserves_builder_index:
forallb(Qz257.entry_ok (builder_index_name false) union_member)(functions guestAst)=true /\
keeps_key (builder_index_name false) union_member union_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem indexed_catalog_group_union {F}(initial s t:state 64 F)hp bs pl rows n bo arr tx log builder buf br tr dst src ret
directory segments records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached Qz15.entry_call initial union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros owns M At (h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Dir (bx & by_ & BR & TR & GR & SX) IX Bin Tin Sizes D S Dst Src Run.
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H' in H;injection H as <-.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog).
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|IndexPart] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold segment_apart in Away|-*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }

destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique,SX.
destruct(group_union_preserves_directory initial s t hp extended pre item (post++fresh) other directory segments records zones ret
M At ltac:(congruence) ltac:(congruence) Peer ltac:(congruence) Unique ExtBounds Dir Al Limit WithIndex SX Run)
as(stop & arrays & Ptr & Align & Span & FinalDir & Growth & WideGroup & Sep & Keep).
set(more:=external_regions segments hp stop)in *.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a (or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
pose proof(direct_union_global_frame s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(replaced_binding_list pre item (post++fresh) arrays)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(B':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old').
{ refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(represents_block_row t tx)tx_rows fresh').
{ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
rewrite NewList in WideGroup,Sep.
assert(Group':instance_group t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready & Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes (or_introl O)R)). }
assert(ND:List.NoDup(map table_address(old'++fresh'))).
{ rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':instance_ready t stop index).
{ destruct IndexReady as(Lo & Width & Wide & Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes index) _ Live (proj1 Span) Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a (or_introl(or_intror Seg))Cell). }
assert(IndexName':FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index))).
{ rewrite(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)Code (proj2 union_preserves_builder_index) _ _ Run).
exact IndexName. }
exists stop,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact FinalDir|split;[exact Active|split]]]].
- exists old',fresh';exact(conj B'(conj T'(conj Group' Sep))).
- split;[|exact W].
intros top xs ys Ht Bx Tx' Gx;unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
destruct(record_groups_agree t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|]]]]]].
+ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
* exact(IndexApart b len p bytes (or_introl Prefix) Part).
* exact(IndexApart b len p bytes (or_intror(or_introl TxPart)) Part).
* pose proof(proj2(proj1 WideGroup r I)p bytes b len (or_intror Part)R)as A.
unfold segment_apart in *;tauto.
+ exact(catalog_relocated_table s t hp stop directory segments records zones index index Dir IndexCatalog IndexReady' eq_refl (or_introl eq_refl)).
Qed.
End Qz15dd.

Module Qz15de.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15dc Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d Qz15dd Qz1565 Qz1569 Qz1509 Qz1564.
Theorem mixed_indexed_block_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz15.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M At (h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
destruct(mixed_union_preserves_directory initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(updated_row_bindings t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-Slot;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)(path_code _ _ (proj1 M) _ _ At)(proj2 union_preserves_builder_index) _ _ Run);exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** destruct Regions as(B & T & C & K & S0).
assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[intros b len Q;apply DirGap;exact(directory_read_piece_origin s t hp top directory parts more records zones Dir (fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qz15de.

Module Qz15df.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15d5 Qz1454 Qz144e Qz144c.
Lemma matched_withdrawal_rows off:List.In off [24;8;40;16;48] ->
exists br tr,List.In br block_rows /\List.In tr tx_rows /\record_offset br=off /\record_offset tr=off /\record_key_size br=record_key_size tr.
Proof.
intros [<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn[block_rows tx_rows List.In];tauto.
Qed.
Theorem active_withdrawal_one_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder cell storage off:
mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->leaf_table_slot s tx 32 storage ->gas_cell s storage 24=Word(n2w 0) ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\leaf_table_slot t tx 32 storage /\
gas_cell t storage 24=Word(n2w 0) /\memory t cell=memory s cell.
Proof.
intros M At In G Front Prior Storage Zero Run.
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
destruct(active_group_union initial en end_ bs pl rows n bo arr tx log builder br tr _ _ val M
(reached_child _ _ _ _ _ _ At Edge) Ge Brow Tr Width De Se Dst Src Body)as(New & Words & Counts).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Old:gas_cell en tx 32=Word storage)
by(change(gas_cell(state_frame en)tx 32=Word storage);rewrite Entry;exact(proj2 Storage)).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Storage)|].
change(gas_cell(state_frame t)tx 32=Word storage);rewrite Exit;unfold gas_cell;change(memory end_ (tx+n2w 32)%w=Word storage).
rewrite(Words tx 72);[exact Old|right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split.
+ change(gas_cell(state_frame t)storage 24=Word(n2w 0));rewrite Exit;change(gas_cell end_ storage 24=Word(n2w 0)).
rewrite(Counts 32 storage ltac:(vm_compute;tauto) Old);change(gas_cell(state_frame en)storage 24=Word(n2w 0));rewrite Entry;exact Zero.
+ change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz15df.

Module Qz15e0.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Theorem direct_growing_catalog_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz15.entry_call initial (union_field_call off)s ->List.In off [24;8;40;16;48] ->
Inv s ->evaluate(union_field_call off,s)=(None,t) ->Inv t /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(matched_withdrawal_rows off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(growing_runtime_catalog_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
destruct(bound_block_union initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as(Gt & Keep).
pose proof(mixed_indexed_block_union initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as Ct.
split;[exact(growing_runtime_catalog_frame end_ t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Exit(conj Gt Ct))|].
assert(P:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(early_catalog_fields_from_region_frame en end_ bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qz15e0.

Module Qz15e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7b1 Qz9f1 Qz1513 Qz144c Qz12f2 Qz7f8 Qz82b Qz192 Qza0 Qz7b2 Qz1d0 Qz1dd Qzf Qzd Qzb Qz1e Qz15 Qz1e3 Qz248 Qz1029 Qz459 Qz7f7 Qz136.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation builder:=(function_body guestFn_update_builder_from_tx).
Definition scan_readers:=map strlit ["htab_item";"htab_get";"memeq";"u256_eq"].
Definition merge_storage_updates:=map strlit ["htab_new";"htab_set";"htab_union_into"].
Definition scan_effects updates f:=listed_builder_call scan_readers f ||listed_builder_call updates f.


Lemma scan_calls_from_writers {F} root(s:state 64 F)P updates:
code s=guest_table ->lexical_frame_calls root s P (listed_builder_call updates) ->
lexical_frame_calls root s P (scan_effects updates).
Proof.
intros C U site x f args cmd ls rt Here Call Allowed Entry z v Run Prev.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(U site x f args cmd ls rt Here Call Writer Entry z v Run Prev)].
refine(call_at_lexical_site root s P (listed_builder_call scan_readers)site x f args cmd ls rt C _ Here Call Reader Entry z v Run Prev).
intros fn vs body loc shape Read Lookup en fin rv At Ev Live.
unfold listed_builder_call in Read;apply existsb_exists in Read as(name & In & Eq);apply bool_decide_spec in Eq;subst fn.
assert(Fm:state_frame fin=state_frame en);[|rewrite Fm;exact Live].
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item);exact(pure_frame (function_body guestFn_htab_item) eq_refl en fin _ (path_code _ _ C _ _ At) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_htab_get);exact(get_return_frame en fin _ (path_code _ _ C _ _ At) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_memeq);exact(comparison_preserves_frame en fin _ (path_code _ _ C _ _ At) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq);exact(pure_frame (function_body guestFn_u256_eq) eq_refl en fin _ (path_code _ _ C _ _ At) Ev).
Qed.
End Qz15e1.

Module Qz15e2.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Import Qz15d6 Qz1532 Qz1507 Qz14eb Qz152a Qz1508 Qz14d4 Qz1457 Qz13fc Qz145a Qz15d5.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzf20 Qzd81 Qzd80 Qz156a Qz15d1 Qzf0f Qz145a Qzd7d.
Import Qz15db Qz15de Qz15d3 Qz15df Qz1454 Qz15af.
Import Qzdff Qz844 Qz847 Qz15d2 Qz1569 Qz257 Qz846 Qza0f Qza0.
Lemma inner_constructor_global_keys :
forallb (fun key=>forallb(entry_ok key field_constructors)(functions guestAst) &&
keeps_key key field_constructors (function_body guestFn_htab_new))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_inner_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->
has_word s(strlit "key_len")(n2w 32) ->has_word s(strlit "cap")(n2w 8) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M Gap [Groups Catalog] K C Run.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(runtime_builder_write_counts s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(returned_record_constructor s t hp 32 32 4 rv M H ltac:(lia) Hi A ltac:(vm_compute;reflexivity) K C Run)
as(_ & top & End & Al & Size & New).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(run_keeps_key key _ Closed (_,s)(proj1 M) Checked _ _ Run). }
assert(Own:owns packet bytes)by(right;auto).
split.
- split.
+ refine(reserved_tables_across_packet s t bs tx msg fence first hp top owns packet bytes Groups H End Al ltac:(lia) Gap Own _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
+ refine(separated_packet_frame_keeps_apart s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M Catalog H End ltac:(lia) Groups Own Gap _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
- assert(P:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Field;apply(early_catalog_fields_from_region_frame s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R W;apply Keep;pose proof(Bounds b len(or_introl(or_introl(or_introl R))));unfold contained_word in W;lia.
Qed.
End Qz15e2.

Module Qz15e3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Definition catalog_scan_writers {F} root (start:state 64 F) (Post:state 64 F->Prop) pl bo updates:=
forall site caller f args body ls rt z v,lreach root start site caller ->calls_here site f args ->
listed_builder_call updates f=true ->entry_call caller f args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->Post caller ->
Post z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory caller a.
Lemma catalog_scan_frame_calls {F} root (start orig:state 64 F) Post pl bo updates:
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
catalog_scan_writers root start Post pl bo updates ->
lexical_frame_calls root start (fun st=>Post st /\forall a,system_early_catalog_cells pl bo a ->memory st a=memory orig a)(listed_builder_call updates).
Proof.
intros Frame W site caller f args body ls rt At Call Allowed Entry z v Run (Layout & Old).
destruct(W site caller f args body ls rt z v At Call Allowed Entry Run(Frame (state_frame caller)caller eq_refl Layout))as(Next & Keep).
split;[exact(Frame z (state_frame z) eq_refl Next)|intros a Field;exact(eq_trans(Keep a Field)(Old a Field))].
Qed.
End Qz15e3.

Module Qz15e4.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15d7 Qz15d8 Qzd81 Qz15cf.
Import Qz15d9.
Import Qz15da Qz80b.
Import Qz1bd Qz12c Qz19a.
Definition indexed_row_key {F}(s:state 64 F) tab key:Prop:=
exists i count keys stride ord leaf,leaf_table_slot s tab 24 count /\w2n i<w2n count /\
leaf_table_slot s tab 32 keys /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 48 ord /\
memory s(order_slot ord i)=Word leaf /\key=(keys+leaf*stride)%w.
Lemma indexed_row_key_owned {F}(s:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
owned_query(table_bytes r)(instance_segments r)key.
Proof.
intros R(i & count & keys & stride & ord & leaf & (_ & C) & I & (_ & K) & (_ & S) & (_ & O) & L & ->).
destruct(reusable_group_member_source_view s hp r R s eq_refl (fun _ _ _ _ _=>eq_refl))as(c & (_ & C') & Rows).
rewrite C in C';injection C' as <-.
destruct(Rows i I)as(ks & st & ord' & leaf' & (_ & K') & (_ & S') & (_ & O') & L' & Q).
rewrite K in K';injection K' as <-;rewrite S in S';injection S' as <-;rewrite O in O';injection O' as <-.
rewrite L in L';injection L' as <-;exact Q.
Qed.
Lemma indexed_peer_query {F}(s:state 64 F)hp (owns:word 64->N->Prop) peers dst src key:
reusable_instance_ready s hp src ->List.In src peers ->table_bytes src=table_bytes dst ->
indexed_row_key s(table_address src)key ->
owned_query(table_bytes dst)(other_segments owns peers)key.
Proof.
intros R I <- Row;destruct(indexed_row_key_owned s hp src key R Row)as(Fit & Q).
split;[exact Fit|intros a X;destruct(Q a X)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell]].
Qed.
End Qz15e4.

Module Qz15e5.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15d7 Qz15d8 Qzd81 Qz15cf.
Import Qz15d9.
Import Qz15da Qz80b.
Import Qz1bd Qz12c Qz19a.
Import Qz15e4.
Import lemmas.
Import Qzdff Qza0f Qz96.
Lemma indexed_row_key_frame {F}(s t:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
indexed_row_key t(table_address r)key.
Proof.
intros(Base & Width & Wide & Rep)(i & count & keys & stride & ord & j & C & I & K & S & O & L & ->) Dom Keep.
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Head).
destruct Rep as(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _).
destruct Lay as((_ & _ & _) & _ & _ & Pc & _ & _ & _ & _ & _ & Count & Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as <-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact V|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia) C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia) K)|split;[exact(Slot 8 _ ltac:(lia) S)|split;[exact(Slot 48 _ ltac:(lia) O)|split;[|reflexivity]]]]]].
rewrite Keep;[exact L|]. unfold order_slot;rewrite Eq,<-(n2w_w2n i) at 1;rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panProps.
Import Qz844.
End Qz15e5.

Module Qz15e6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.


Lemma inner_lookup_parameters (table:fmap funname(list(varname*shape)*(prog 64*shape))) f p body (ls:fmap varname(v 64)) rt:
FLOOKUP table f=Some([(strlit "key_len",One);(strlit "cap",One)],(p,One)) ->
lookup_code table f [ValWord(n2w 32);ValWord(n2w 8)]=Some(body,(ls,rt)) ->
body=p /\FLOOKUP ls(strlit "key_len")=Some(ValWord(n2w 32)) /\FLOOKUP ls(strlit "cap")=Some(ValWord(n2w 8)).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|discriminate].
intros [= -> <- _];split;[reflexivity|split];vm_compute;reflexivity.
Qed.
End Qz15e6.

Module Qz15e7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Definition allocate_merge_inner:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Lemma merge_inner_allocation_frame {F}(s t:state 64 F)hp r key:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
indexed_row_key s(table_address r)key ->evaluate(allocate_merge_inner,s)=(None,t) ->
indexed_row_key t(table_address r)key /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\forall name,name<>strlit "binner" ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros M H Fit R Key Run.
destruct(returning_local_call s t (Some(strlit "binner")) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & _).
split.
- change(indexed_row_key (state_frame t)(table_address r)key);rewrite Frame.
apply(indexed_row_key_frame s mid hp r key R Key (proj1(evaluate_invariants _ _ _ _ Body)));exact(constructor_heap_prefix (set_locals ls(dec_clock s)) mid hp rv M H Fit Body).
- split;[intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(constructor_heap_prefix (set_locals ls(dec_clock s)) mid hp rv M H Fit Body a Bound)|].
intros name Ne;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz15e7.

Module Qz15e8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz102a Qz12c Qz1bd Qz96.
Definition publish_merge_inner:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Lemma merge_miss_reaches_publication {F}(s t:state 64 F)site args:
lreach(Seq allocate_merge_inner publish_merge_inner)s site t ->calls_here site(strlit "htab_set")args ->
evaluate(allocate_merge_inner,s)=(None,t).
Proof.
intros R Call;destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
- destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q1 & u1 & Step & _)];[subst site;destruct Call as[Bad _];discriminate Bad|inversion Step].
- destruct(lreach_first _ _ _ _ Tail)as[(_ & Eq)|(q1 & u1 & Step & _)];[subst;assumption|inversion Step].
Qed.
Theorem merge_miss_row_at_setter {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->gas_cell s bs 32=Word dst ->gas_cell s tx 32=Word(table_address r) ->
has_word s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
indexed_row_key s(table_address r)key ->
lreach(Seq allocate_merge_inner publish_merge_inner)s site t ->calls_here site(strlit "htab_set")args ->
has_word t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
gas_cell t bs 32=Word dst /\gas_cell t tx 32=Word(table_address r) /\indexed_row_key t(table_address r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(merge_inner_allocation_frame s t hp r key M H Fit R Key(merge_miss_reaches_publication s t site args At Call))as(Row & Keep & Loc).
split;[unfold has_word;rewrite Loc by discriminate;exact Bind|split;[rewrite Loc by discriminate;exact Item|]].
split;[unfold gas_cell;rewrite Keep;[exact D|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[unfold gas_cell;rewrite Keep;[exact S|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|exact Row].
Qed.
End Qz15e8.

Module Qz15e9.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15d7 Qz15d8 Qzd81 Qz15cf.
Import Qz15d9.
Import Qz15da Qz80b.
Theorem mixed_ordered_insertion {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall x,query_words key(table_bytes dst)x ->exists b len,other_segments owns(pre++post)b len /\contained_word b len x) ->
w2n key+table_bytes dst<=dimword 64 ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
instance_ready t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(insert_block_row_with_reusable_peers s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz15e9.

Module Qz15ea.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz257 Qz846.
Lemma inner_constructor_journal_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) && keeps_key key field_constructors(function_body guestFn_htab_new))[strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Definition named_inner_constructor name:prog 64:=Call(Some(Some(Local,name),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Theorem named_inner_group {F}(s t:state 64 F)name hp owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
reusable_instance_group s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(named_inner_constructor name,s)=(None,t) ->
(forall k,k<>name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall k,List.In k [strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\ exists top dst,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
has_word t name hp /\table_address dst=hp /\table_bytes dst=32 /\table_stride dst=32 /\
instance_ready t top dst /\(forall r,List.In r peers ->table_address r<>hp) /\
reusable_instance_group t top owns(dst::peers).
Proof.
intros M H Base Fit Al G Bounds Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(returned_record_constructor en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Body)as(-> & top & New).
assert(After:created_table t hp top 32 32)by(change(created_table(state_frame t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr & A & Span & Empty).
set(spec:=Build_record_table 0 32 32 8).
destruct(empty_row_instance t hp top spec Base ltac:(unfold spec,row_compatible;vm_compute;intuition congruence) Empty)as(dst & Addr & Size & Stride & Ready).
assert(Older:forall r,List.In r peers ->forall b n,instance_segments r b n ->w2n b+n<=w2n hp).
{ intros r In b n Seg;destruct(proj1(proj1 G r In))as(L & W & Wide & Rep);exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b n Seg))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:reusable_instance_group t top owns peers).
{ apply(runtime_group_data_frame s t hp top owns peers G ltac:(lia) Dom Byte);intros r b n a I Seg Cell.
change(memory(state_frame t)a=memory s a);rewrite Frame;apply(constructor_heap_prefix en mid hp _ M H Fit Body).
pose proof(Older r I b n Seg);unfold contained_word in Cell;lia. }
split;[intros k Ne;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split.
{ intros k I;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)inner_constructor_journal_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed (_,en)(proj1 M) Checked _ _ Body). }
split;[intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Frame;exact(constructor_heap_prefix en mid hp _ M H Fit Body x Cell)|].
exists top,dst;refine(conj Ptr(conj A(conj Span(conj _(conj Addr(conj Size(conj Stride(conj Ready(conj _ _))))))))).
- unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros r In Eq;pose proof(Older r In (table_address r)88(or_introl(conj eq_refl eq_refl)))as End;rewrite Eq in End;lia.
- split.
+ intros r [<-|In];[|exact(proj1 Old r In)]. split.
* destruct Ready as(L & W & Wide & Rep);exact(conj L(conj W(conj Wide(fresh_contents_reusable _ _ _ _ _ _ Rep)))).
* intros b n c k Owned Seg;pose proof(instance_span t top dst c k Ready Seg)as Bound;rewrite Addr in Bound;specialize(Bounds b n Owned);left;lia.
+ intros r q [<-|Ir] [<-|Iq] Ne;try contradiction;[| |exact(proj2 Old r q Ir Iq Ne)].
* intros b n c k S Q;pose proof(Older q Iq b n S);pose proof(instance_span t top dst c k Ready Q)as Bound;rewrite Addr in Bound;left;lia.
* intros b n c k S Q;pose proof(Older r Ir c k Q);pose proof(instance_span t top dst b n Ready S)as Bound;rewrite Addr in Bound;right;lia.
Qed.
End Qz15ea.

Module Qz15eb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15ea.
Theorem merge_allocates_separated_inner {F}(s t:state 64 F)hp owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
reusable_instance_group s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(allocate_merge_inner,s)=(None,t) ->
exists top dst,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
has_word t(strlit "binner")hp /\table_address dst=hp /\table_bytes dst=32 /\table_stride dst=32 /\
instance_ready t top dst /\(forall r,List.In r peers ->table_address r<>hp) /\
reusable_instance_group t top owns(dst::peers).
Proof. intros M H B Fit A Gr Bounds Run;exact(proj2(proj2(proj2(named_inner_group s t(strlit "binner")hp owns peers M H B Fit A Gr Bounds Run)))). Qed.
End Qz15eb.

Module Qz15ec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz12c Qz1bd Qz96.
Import Qz15e8 Qz82b Qz7b2 Qz102a.

Definition miss_arm:prog 64:=Seq allocate_merge_inner publish_merge_inner.
Definition get_inner_cont:prog 64:=Dec(strlit "binner")One(panLang.Const(n2w 0))
(Seq(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])).
Definition get_outer_entry:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]get_inner_cont.
Lemma lookup_to_publication {F}(s t:state 64 F)site args:
code s=guest_table ->lreach get_outer_entry s site t ->calls_here site(strlit "htab_set")args ->
exists mid,state_frame mid=state_frame s /\
(forall k,k<>strlit "m" ->k<>strlit "binner" ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k) /\
lreach miss_arm mid site t.
Proof.
intros C At Call;unfold get_outer_entry in At.
destruct(lreach_first _ _ _ _ At)as[(EQ & _)|(q & u & E & Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with H:Qz1d0.entry_call s _ _ _ _ _|-_=>destruct H as(vs & Args & Lookup & Tick) end.
rewrite C in Lookup;lookup_merge_table_body Lookup (function_body guestFn_htab_get).
match goal with B:evaluate(function_body guestFn_htab_get,?en)=(Some(panSem.Return _),?z)|-_=>pose proof(get_return_frame en z _ C B)as Frame end.
unfold get_inner_cont in Tail;destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & d & Edge & From)];[subst site;contradiction|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ From)as[(EQ & _)|(q & w & Branch & Last)];[subst site;contradiction|].
inversion Branch;subst.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Last Call)as Bad;change(List.In args [])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Last)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(negb _)in End.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ End Call)as Bad;change(List.In args [])in Bad;exact Bad. }
lazymatch type of End with lreach _ ?mid _ _=>exists mid end;split;[exact Frame|split;[|exact End]].
intros k N1 N2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz15ec.

Module Qz15ed.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz102a Qz12c Qz1bd Qz96.
Import Qz15ec Qz15e8 Qzd8d.
Lemma merge_ready_across_frame {F}(s t:state 64 F)hp r:
state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros Frame(Base & Width & Wide & Rep);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep(N.le_refl _)Width eq_refl
(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame));intros b n cell Seg W;exact(f_equal (fun m=>m cell)(f_equal (@memory 64 F)Frame)).
Qed.
Theorem merge_lookup_row_at_setter {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->gas_cell s bs 32=Word dst ->gas_cell s tx 32=Word(table_address r) ->
has_word s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
indexed_row_key s(table_address r)key ->
lreach get_outer_entry s site t ->calls_here site(strlit "htab_set")args ->
has_word t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
gas_cell t bs 32=Word dst /\gas_cell t tx 32=Word(table_address r) /\indexed_row_key t(table_address r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(lookup_to_publication s t site args (proj1 M) At Call)as(mid & Frame & Loc & Reach).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact M).
assert(Hm:heap_ptr_at mid hp)by(change(heap_ptr_at(state_frame mid)hp);rewrite Frame;exact H).
assert(Dm:gas_cell mid bs 32=Word dst)by(change(gas_cell(state_frame mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:gas_cell mid tx 32=Word(table_address r))by(change(gas_cell(state_frame mid)tx 32=Word(table_address r));rewrite Frame;exact S).
assert(Row:indexed_row_key mid(table_address r)key)by(change(indexed_row_key(state_frame mid)(table_address r)key);rewrite Frame;exact Key).
refine(merge_miss_row_at_setter mid t hp r key value bs tx dst site args Mm Hm Fit(merge_ready_across_frame s mid hp r Frame R) B T Dm Sm _ _ Row Reach Call).
all:unfold has_word in *;rewrite Loc by discriminate;assumption.
Qed.
End Qz15ed.

Module Qz15ee.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15d7 Qz15d8 Qzd81 Qz15cf.
Import Qz15d9.
Import Qz15da Qz80b.
Import Qz1bd Qz12c Qz19a.
Import Qz15e4.
Lemma classified_row_keys {F}(s:state 64 F) tab P:
classified_rows s tab P ->classified_rows s tab(indexed_row_key s tab).
Proof.
intros(c & C & Rows);exists c;split;[exact C|intros i I].
destruct(Rows i I)as(ks & str & ord & j & K & S & O & L & _).
exists ks,str,ord,j;split;[exact K|split;[exact S|split;[exact O|split;[exact L|]]]].
exists i,c,ks,str,ord,j;auto 8.
Qed.
End Qz15ee.

Module Qz15ef.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz12c Qz1bd Qz96.
Import Qz15e8 Qz82b Qz7b2 Qz102a.

Import Qz15ec Qz15ed Qz15ee Qz803 Qz15d8 Qz801 Qz800 Qz1d6 Qz192 Qz15e4.
Import list.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Definition merge_item_guard:exp 64:=Cmp asm.NotEqual(RField 0(Var Local(strlit "s")))(panLang.Const(n2w 0)).
Definition merge_item_tail:prog 64:=Seq(If merge_item_guard get_outer_entry Skip)
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition merge_iteration:prog 64:=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "outer");Var Local(strlit "i")]merge_item_tail.


Lemma merge_item_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz1d0.entry_call x(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]body ls rt ->
body=item_body /\exists aw i,has_word x(strlit "outer")aw /\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C (vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "outer"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[aw ->]end.
match goal with H:snd (_,One)=shape_of i |- _=>destruct(shaped_one i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma iteration_reaches_lookup {F}(s t:state 64 F)site args:
lreach merge_item_tail s site t ->calls_here site(strlit "htab_set")args ->
(exists w,eval s merge_item_guard=Some(ValWord w) /\w<>n2w 0) /\lreach get_outer_entry s site t.
Proof.
intros R Call;unfold merge_item_tail in R.
destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Tail Call)as Bad;change(List.In args [])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(allcalls_reach _ _ _ _ _ _ End Call)as Bad;change(List.In args [])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End Qz15ef.

Module Qz15f0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz15cf Qz15d2 Qz1513 Qz7b1 Qz7b0 Qzd81 Qzf20 Qz1a0 Qz1565 Qz14f9 Qz1bd Qz15af Qz1e3 Qza0 Qz1e Qz15 Qzd Qzf Qz1dd Qz1d0 Qzb Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz15d3 Qz15e0 Qz144c Qzcfb Qzd7d Qzd77 Qzd80.
Import Qz15e1 Qz1029 Qz12f2 Qz30f Qz9f1.
Import extra.
Import panLang.
Import Qz15e2 Qz15e3 Qz1038 Qz2ef.
Import Qz844 Qz15e4 Qz15e5 Qz15e6 Qz822 Qzd81 Qz9b.
Import Qz15e7 Qz12c Qz1bd Qz96.
Import Qz15e8 Qz82b Qz7b2 Qz102a.

Import Qz15ec Qz15ed Qz15ee Qz803 Qz15d8 Qz801 Qz800 Qz1d6 Qz192 Qz15e4.
Import list.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz15ef Qz15ee.
Import Qz195 Qz19a Qza0c Qz953.
Lemma union_iteration_reaches_lookup {F}(s t:state 64 F)site args:
lreach merge_item_tail s site t ->calls_here site(strlit "htab_union_into")args ->
(exists w,eval s merge_item_guard=Some(ValWord w) /\w<>n2w 0) /\lreach get_outer_entry s site t.
Proof.
intros R Call;unfold merge_item_tail in R.
destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Tail Call)as Bad;change(List.In args [])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(allcalls_reach _ _ _ _ _ _ End Call)as Bad;change(List.In args [])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End Qz15f0.

Module Qz15f1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Definition indexed_inner_values {F}(s:state 64 F)r sources:=
forall i count leaf v,leaf_table_slot s(table_address r)24 count ->w2n i<w2n count ->
memory s(order_slot(array_order(table_arrays_at r))i)=Word leaf ->
memory s(node_field_word(array_nodes(table_arrays_at r))leaf(n2w 8))=Word v ->
exists src,List.In src sources /\table_address src=v /\table_bytes src=32.
End Qz15f1.

Module Qz15f2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Definition storage_outer_publication:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local(strlit "outer");Var Local(strlit "addr");Var Local(strlit "inner")].


Definition storage_constructor_stmt:prog 64:=Call(Some(Some(Local,strlit "inner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition storage_write_miss:=Seq storage_constructor_stmt storage_outer_publication.
End Qz15f2.

Module Qz15f3.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz510 Qz5a3 Qz198.
Import Qz540 Qz53d Qz517 Qz53f.
Import Qze1c Qze36 Qz820 Qz1be Qz197 Qz82c.

(* A pool-reused leaf receives the inserted value at +8. *)
Theorem recycled_leaf_value {F}(s t:state 64 F) tab free successor next size stride keys nodes order pos cap value ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab free next cap stride ->free<>n2w 0 ->valid_field s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes free(n2w 8))=value.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n heap_limit)with 2952790016 in RoomO.
rewrite leaf_allocation_code in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(allocate_free_node_head entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz & Changed).
destruct(allocate_free_node_result entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(constructed_leaf_value pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(bind_same _ _ _)Vp Ready Tail).
Qed.

(* htab_new_leaf from the pool keeps allocated_terminals: the reused node gets the leaf tag and an
   owned value, and no other node changes. *)
Theorem recycled_leaf_terminals {F}(s t:state 64 F) tab free successor next size stride keys nodes order pos cap(w:word 64) ret owns:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
node_header s tab free next cap stride ->free<>n2w 0 ->valid_field s nodes free 0 successor ->w2n free<=cap ->w2n pos<cap ->
w2n next<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes(n2w(size*8))next owns ->allocated_terminals t nodes(n2w(size*8))next owns.
Proof.
intros M T V Own Head Nonzero Link Ix P Nx Layout0 Run Alloc i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- unfold node_link in Val;rewrite(recycled_leaf_value s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)in Val.
injection Val as <-;exact Own.
- destruct(recycled_leaf_old_records s t tab free successor next size stride keys nodes order pos cap _ ret M T V Head Nonzero Link Ix P Layout0 Run)as(Old & _).
unfold node_link in Tag,Val;rewrite Old in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.
End Qz15f3.

Module Qz15f4.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1a0.
Import Qz195 Qz19a Qz9ac Qz760 Qz763 Qz764 Qz768 Qz769 Qzd8e Qzd92 Qz76f Qzdb4 Qz76c Qzdad.

Open Scope N_scope.

(* Live leaves' value words (node+8) satisfy owns. *)



Lemma node_offsets_distinct nodes(x y:word 64) o1 o2:
o1<32 ->o2<32 ->o1<>o2 ->node_field_word nodes x(n2w o1)<>node_field_word nodes y(n2w o2).
Proof.
intros A B D Hit;apply(f_equal low_five)in Hit;unfold node_field_word in Hit.
rewrite !low_five_add,!low_five_stride,!low_five_nat in Hit.
rewrite N.add_0_l,!(N.mod_small _ 32)in Hit by lia.
set(c:=low_five nodes)in *;assert(c<32)by(unfold c,low_five;apply N.mod_lt;lia).
pose proof(N.div_mod(c+o1)32 ltac:(lia));pose proof(N.div_mod(c+o2)32 ltac:(lia)).
assert((c+o1)/32<=1)by(apply N.div_le_upper_bound;lia).
assert((c+o2)/32<=1)by(apply N.div_le_upper_bound;lia).
lia.
Qed.

Lemma node_index_injective nodes(x y:word 64) o cap:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n x<=cap ->w2n y<=cap ->o<32 ->
node_field_word nodes x(n2w o)=node_field_word nodes y(n2w o) ->x=y.
Proof.
intros Room X Y O E;apply(f_equal w2n)in E.
assert(Ow:w2n(n2w o:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]).
rewrite !(bounded_node_field nodes _ _ cap)in E by assumption.
apply word_eq_w2n;lia.
Qed.

Lemma header_not_node tab nodes order cap off(x:word 64) o:
array_ranges tab nodes order cap ->off<88 ->w2n x<=cap ->o<32 ->(tab+n2w off)%w<>node_field_word nodes x(n2w o).
Proof.
intros(TR & NR & OR) Off X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia).
rewrite(bounded_node_field nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
lia.
Qed.

Lemma order_word_w2n order(i:word 64) cap:
w2n order+(cap+1)*8<=dimword 64 ->w2n i<=cap ->w2n(order_slot order i)=w2n order+w2n i*8.
Proof.
intros Room I;unfold order_slot,word_add,word_mul;rewrite !w2n_n2w.
change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;reflexivity.
Qed.

Lemma order_not_node tab nodes order cap(j x:word 64) o:
array_ranges tab nodes order cap ->w2n j<=cap ->w2n x<=cap ->o<32 ->order_slot order j<>node_field_word nodes x(n2w o).
Proof.
intros(TR & NR & OR) J X O E;apply(f_equal w2n)in E.
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
rewrite(order_word_w2n order j cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes _ _ cap)in E by(first[assumption|change(dimword 64)with 18446744073709551616;lia|rewrite w2n_n2w,N.mod_small;[lia|change(o<18446744073709551616);lia]]).
rewrite w2n_n2w,N.mod_small in E by(change(o<18446744073709551616);lia).
lia.
Qed.

Lemma prepared_node0 m tab leaf nodes order cap(x:word 64):
load_table m tab 40=nodes ->load_table m tab 48=order ->array_ranges tab nodes order cap ->w2n x<=cap ->
w2n(lookup_word m nodes leaf 16)<=cap ->
prepared_delete m tab leaf(node_field_word nodes x(n2w 0))=m(node_field_word nodes x(n2w 0)).
Proof.
intros N40 N48 R X Pos.
unfold prepared_delete;cbv zeta;rewrite N40.
rewrite put_away by(intro E;exact(header_not_node tab nodes order cap 24 x 0 R ltac:(lia) X ltac:(lia)(eq_sym E))).
unfold shuffled_from_input,shuffled_memory;cbv zeta;rewrite N48.
destruct(bool_decide _);[reflexivity|].
rewrite put_away by(intro E;exact(node_offsets_distinct nodes x _ 0 16 ltac:(lia) ltac:(lia) ltac:(lia) E)).
rewrite put_away by(intro E;exact(order_not_node tab nodes order cap _ x 0 R Pos X ltac:(lia)(eq_sym E))).
reflexivity.
Qed.

(* A successful delete of leaf never writes a surviving leaf's value word. *)
End Qz15f4.

Module Qz15f5.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qz15f3 Qz82c Qz834 Qz15f4 Qz821 Qze3b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The root store at tab+56 of publish_leaf never writes a node word. *)
Lemma publish_leaf_terminals {F}(s t:state 64 F) tab ks ns ord pos size stride cap idx bits next owns ret:
has_word s(strlit "t")tab ->has_word s(strlit "nl")idx ->insertion_table_layout s tab ks ns ord pos size stride cap ->w2n next<=cap+1 ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits next owns ->allocated_terminals t ns bits next owns.
Proof.
intros T I Lay Max E Alloc;pose proof Lay as(R & _).
destruct(return_after_store _ _ _ _ _ _ E)as(u & Put & End).
destruct(stored_word _ _ _(Var Local(strlit "nl"))_ _(increment_eval _ _ _(n2w 56)T)I Put)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ Eu;subst t|discriminate End].
intros i v Ii Tag Val;unfold node_link in Tag,Val;change(memory(empty_locals u))with(memory u)in Tag,Val.
assert(Ic:w2n i<=cap)by lia.
rewrite Other in Tag by(intro Eq;exact(header_not_node tab ns ord cap 56 i 24 R ltac:(lia) Ic ltac:(lia)(eq_sym Eq))).
rewrite Other in Val by(intro Eq;exact(header_not_node tab ns ord cap 56 i 8 R ltac:(lia) Ic ltac:(lia)(eq_sym Eq))).
exact(Alloc i v Ii Tag Val).
Qed.

(* The recycled first-insert arm keeps allocated_terminals at the unchanged frontier. *)
Theorem recycled_arm_terminals {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns(n2w(size*8))next owns ->allocated_terminals t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Run Alloc.
pose proof Pool as(_ & _ & All & Link & _);inversion All as[|? ? [Inside _] _];subst.
pose proof Layout as(R & _).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
assert(B:w2n i<=cap)by lia.
assert(Acc:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Align R B)]).
assert(Cap:2<=cap)by lia.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(recycled_leaf_layout entry z tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap(Word w)val M eq_refl eq_refl Head Nz Acc B ltac:(change(0<cap);lia) Layout Call)
as(-> & _ & _ & Layz).
pose proof(recycled_leaf_terminals entry z tab i(pool_head rest)next size stride ks ns ord(n2w 0)cap w _ owns M eq_refl eq_refl Own Head Nz Acc B ltac:(change(0<cap);lia) ltac:(lia) Layout Call Alloc)as Leafed.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
exact(publish_leaf_terminals pre u tab ks ns ord _ size stride cap i _ next owns ret(bind_other s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(bind_same _ _ _) Layz ltac:(lia) Tail Leafed).
Qed.

(* htab_set on an empty table with a nonempty pool: the find_leaf miss, then the recycled arm. *)
Theorem recycled_empty_terminals {F}(s t:state 64 F)r next i rest w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes r in let stride:=table_stride r in let cap:=array_capacity a in
sourceBase<=w2n tab ->aligned 3 ns ->insertion_table_layout s tab ks ns ord(n2w 0)size stride cap ->
node_header s tab i next cap stride ->free_node_pool s tab ns next(fun _=>False)(i::rest) ->
w2n next<=cap ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
root_known_empty s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns(n2w(size*8))next owns ->allocated_terminals t ns(n2w(size*8))next owns.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Max M T V Own Empty Run Alloc.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(ValWord w)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[res|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab i next cap stride)by(unfold node_header,gas_cell;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab ks ns ord(n2w 0)size stride cap)by(change(insertion_table_layout z tab ks ns ord(n2w 0)size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
assert(Pool0:free_node_pool st0 tab ns next(fun _=>False)(i::rest))by(exact(pool_memory_frame s st0 _ _ _ _ _ Mem Dom Pool)).
assert(Alloc0:allocated_terminals st0 ns(n2w(size*8))next owns)by(unfold allocated_terminals,node_link;change(memory st0)with(memory z);rewrite Mem;exact Alloc).
exact(recycled_arm_terminals st0 fin r next i rest w ret owns Low Align Layout0 Head0 Pool0 Max(mapped_preserved _ entry _ _ Call M)T0 V0 Own R Alloc0).
Qed.

(* Valued htab_set on an empty reusable table: the new leaf's value word is owned. *)
Theorem empty_set_terminals {F}(s t:state 64 F)hp r w ret owns:
let tab:=table_address r in let bits:=(n2w(table_bytes r)*n2w 8)%w in
reusable_instance_ready s hp r ->root_known_empty s tab ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->owned_terminal_table s tab bits owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owned_terminal_table t tab bits owns.
Proof.
intros tab bits (Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape) Empty M T V Own Owned Run.
unfold tab in *.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Owned as(ns0 & next0 & S40 & S64 & Rows).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as H64.
destruct Ns as[_ N40];destruct S40 as[_ A40];rewrite N40 in A40;injection A40 as <-.
destruct H64 as[_ N64];destruct S64 as[_ A64];rewrite N64 in A64;injection A64 as <-.
unfold bits in Rows|-*;rewrite word_mul_n2w in Rows|-*.
destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold pool_balance in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:table_contents s hp tab(table_bytes r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(fresh_first_linked_set s t r hp(Word w)ret Fresh Empty M T V Run)as(_ & Lt & Ht & _).
pose proof(empty_table_set_value s t tab(n2w 1)(table_bytes r)(table_stride r)_ _ _(n2w 0)(array_capacity(table_arrays_at r))(Word w)ret M T V Empty Head
ltac:(change(1<=array_capacity(table_arrays_at r));lia) ltac:(change(0<array_capacity(table_arrays_at r));lia) Lay Run)as Stored.
exists(array_nodes(table_arrays_at r)),(n2w 2).
pose proof Lt as(_ & _ & _ & _ & _ & _ & _ & _ & Nt & _).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
intros j v J Tag Val;change(0<w2n j<2)in J;assert(Ej:j=n2w 1)by(apply word_eq_w2n;change(w2n j=1);lia).
subst j;unfold node_link in Val;rewrite Stored in Val;injection Val as <-;exact Own.
- assert(Pool':free_node_pool s tab(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j [B _];split;[exact B|tauto]. }
destruct(recycled_empty_set s t r next i rest(Word w)ret Base An Lay Head Pool' Bal(proj2 Nx) M T V Empty Run)as(_ & Lt & Ht & _).
exists(array_nodes(table_arrays_at r)),next.
pose proof Lt as(_ & _ & _ & _ & _ & _ & _ & _ & Nt & _).
split;[exact Nt|split;[exact(Ht 64 _(or_intror(or_introl eq_refl)))|]].
exact(recycled_empty_terminals s t r next i rest w ret owns Base An Lay Head Pool'(proj2 Nx) M T V Own Empty Run Rows).
Qed.
End Qz15f5.

Module Qz15f6.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze34 Qzdc8 Qzdcb Qzdcc Qz5c9 Qz817.
Definition relocated_row r keys nodes order:=
Build_table_instance(table_address r)(table_bytes r)(table_lanes r)
(Build_table_arrays keys nodes order(array_capacity(table_arrays_at r))).
Import Qz82c Qz834 Qz837 Qze34 Qzdc8 Qz5be Qzdc7.

(* A full reusable row with an empty pool grows on insertion; its free head is 0, so it is a
   ready routed table and SetterTerminalValues covers the whole set, relocation included. *)
Lemma linked_ready_routed {F}(s:state 64 F) tab keys nodes order size stride cap pos next:
linked_ready s tab keys nodes order size stride cap pos next ->ready_routed_table s tab keys nodes order size stride cap pos next.
Proof. intros(LH & root & live & tag & (Routed & _) & Before);split;[exact LH|exists root,live,tag;exact(conj Routed Before)]. Qed.

Theorem growing_set_terminals {F}(s t:state 64 F)hp r pos frontier live tag root key w ret owns:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")w ->owns w ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s(array_nodes a)(n2w size*n2w 8)%w frontier owns ->
owned_terminal_table t tab(n2w size*n2w 8)%w owns.
Proof.
intros a tab cap size(Base & Width & Wide & Min & Ak & An & Ao & End & Rep) Pos Row AtCap Heap Limit M T K V Own Run Alloc.
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as LR.
pose proof(linked_ready_routed _ _ _ _ _ _ _ _ _ _ LR)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
assert(Nz:0<w2n frontier)by(destruct Nx;lia).
assert(Le:w2n frontier<=cap)by lia.
exact(setter_terminal_values s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qza12.table_stride r)cap frontier w key ret owns
Ready Nz Le Room Cap Heap Limit KBase An Ao End M T V K Width Alloc Own Run).
Qed.
End Qz15f6.

Module Qz15f7.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1a0.
Import Qz195 Qz19a Qz9ac Qz760 Qz763 Qz764 Qz768 Qz769 Qzd8e Qzd92 Qz76f Qzdb4 Qz76c Qzdad.
Import Qz197 Qz198 Qz537 Qz82c Qz15f4.

Open Scope N_scope.

(* A successful delete writes no node word at offset 24, and no value word (+8) of a node whose
   tag field is the leaf bits; so allocated_terminals survives, free-pool nodes included. *)
Lemma node_word_not_written m tab leaf nodes order cap root bits live tag(j:word 64) o:
load_table m tab 40=nodes ->load_table m tab 48=order ->array_ranges tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(lookup_word m nodes leaf 16)<=cap ->
journal_parent_links m nodes root bits live tag ->
(forall i,live i ->m(node_field_word nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n j<=cap ->o<32 ->o<>0 ->o<>16 ->
(o=8 ->m(node_field_word nodes j(n2w 24))=Word bits) ->
~List.In(node_field_word nodes j(n2w o))(deletion_slots m tab leaf).
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Ij O O0 O16 LeafTag.
pose proof Links as[NZ RP Back Dist Parent].
destruct(Parent leaf Ll Nr)as(Lp & Tp & _).
set(p:=lookup_word m nodes leaf 0)in *.
pose proof(Bound p Lp)as Ip;pose proof(Bound leaf Ll)as Il.
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Hdr:forall off,off<88 ->(tab+n2w off)%w<>node_field_word nodes j(n2w o))
by(intros off Off;exact(header_not_node tab nodes order cap off j o R Off Ij O)).
assert(Off:forall(x:word 64) o',o'<32 ->o'<>o ->node_field_word nodes x(n2w o')<>node_field_word nodes j(n2w o))
by(intros x o' O' D;exact(node_offsets_distinct nodes x j o' o O' O D)).
unfold deletion_slots;cbv zeta;rewrite N40,N48.
unfold repair_slots,repair_parent,repair_sibling;cbv zeta.
rewrite(prepared_node0 m tab leaf nodes order cap leaf N40 N48 R Il Pos).
change(theWord(m(node_field_word nodes leaf(n2w 0))))with p.
rewrite(prepared_node0 m tab leaf nodes order cap p N40 N48 R Ip Pos).
set(g:=theWord(m(node_field_word nodes p(n2w 0))))in *.
cbn[List.In app].
intros H;destruct H as[H|H];[exact(Hdr 24 ltac:(lia) H)|].
apply List.in_app_or in H;destruct H as[H|H].
{ destruct(bool_decide _)in H;[contradiction|cbn[List.In]in H].
destruct H as[H|[H|[]]];[exact(order_not_node tab nodes order cap _ j o R Pos Ij O H)|exact(Off _ 16 ltac:(lia) ltac:(lia) H)]. }
cbn[List.In]in H;destruct H as[H|[H|H]];[exact(Off _ 0 ltac:(lia) ltac:(lia) H)|exact(Hdr 72 ltac:(lia) H)|].
destruct(bool_decide _)in H;cbn[List.In]in H.
- destruct H as[H|[]];exact(Hdr 56 ltac:(lia) H).
- destruct H as[H|[H|[H|[H|[]]]]].
+ exact(Off _ 0 ltac:(lia) ltac:(lia) H).
+ unfold relink_address in H;destruct(bool_decide(g=n2w 0))eqn:G0 in H;[exact(Hdr 56 ltac:(lia) H)|].
assert(G1:g<>n2w 0)by(intro Z;apply(proj2(bool_decide_spec(g=n2w 0)))in Z;congruence).
destruct(bool_decide _)in H;[|exact(Off _ 16 ltac:(lia) ltac:(lia) H)].
destruct(N.eq_dec o 8)as[->|Ne];[|exact(Off _ 8 ltac:(lia) ltac:(lia) H)].
destruct(classical_dec(p=root))as[Pr|Pn].
* apply G1;unfold g;rewrite Pr;exact RP.
* destruct(Parent p Lp Pn)as(Lg & Tg & _).
pose proof(node_index_injective nodes g j 8 cap Room(Bound g Lg)Ij ltac:(lia) H)as Eg.
apply Tg;change(tag g=bits).
pose proof(Tags g Lg)as Tgw;change(lookup_word m nodes p 0)with g in Tgw;rewrite Eg,(LeafTag eq_refl)in Tgw.
injection Tgw as E;rewrite Eg;exact(eq_sym E).
+ exact(Off _ 0 ltac:(lia) ltac:(lia) H).
+ exact(Hdr 72 ltac:(lia) H).
Qed.

Theorem delete_allocated_terminals {F}(s t:state 64 F) tab leaf nodes order cap root bits live tag next owns:
load_table(memory s)tab 40=nodes ->load_table(memory s)tab 48=order ->array_ranges tab nodes order cap ->
(forall i,live i ->w2n i<=cap) ->w2n(lookup_word(memory s)nodes leaf 16)<=cap ->
journal_parent_links(memory s)nodes root bits live tag ->
(forall i,live i ->memory s(node_field_word nodes i(n2w 24))=Word(tag i)) ->
live leaf ->leaf<>root ->w2n next<=cap+1 ->
memory t=selected_delete(memory s)tab leaf ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns.
Proof.
intros N40 N48 R Bound Pos Links Tags Ll Nr Nx M Alloc i v I Tag Val.
assert(Ij:w2n i<=cap)by lia.
unfold node_link in Tag,Val;rewrite M in Tag,Val.
rewrite deletion_slots_frame in Tag
by exact(node_word_not_written _ tab leaf nodes order cap root bits live tag i 24 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intro E;discriminate E)).
rewrite deletion_slots_frame in Val
by exact(node_word_not_written _ tab leaf nodes order cap root bits live tag i 8 N40 N48 R Bound Pos Links Tags Ll Nr Ij ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros _;exact Tag)).
exact(Alloc i v I Tag Val).
Qed.

(* allocated_terminals covers every live leaf. *)



Import Qz191 Qz593 Qz1c3 Qzc4 Qz9c Qz594.
(* Existing key: update_existing stores value at leaf+8 and nothing else. *)
Lemma update_existing_value {F}(s t:state 64 F) nodes idx(w:word 64) ret:
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->memory t(node_field_word nodes idx(n2w 8))=Word w.
Proof.
intros Nodes Leaf V Run.
change(evaluate(Seq(Store existing_value_address(Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;
destruct(_<=?_)in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx(n2w 8)))).
{ unfold existing_value_address;cbn[eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
exact(proj1(proj2(stored_word s u _ _ _ _ A V Write))).
Qed.

Theorem overwrite_allocated_terminals {F}(s t:state 64 F) tab nodes order cap idx(w:word 64) bits next owns ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n next<=cap+1 ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->
eval s(Var Local(strlit "value"))=Some(ValWord w) ->owns w ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns.
Proof.
intros R Ix Nx Nodes Leaf V Own Run Alloc i v I Tag Val.
destruct(update_existing_footprint s t nodes idx(Word w)ret Nodes Leaf V Run)as(_ & Mem).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold node_link in Tag,Val.
rewrite Mem in Tag by exact(node_offsets_distinct nodes i idx 24 8 ltac:(lia) ltac:(lia) ltac:(lia)).
destruct(classical_dec(i=idx))as[->|Ne].
- rewrite(update_existing_value s t nodes idx w ret Nodes Leaf V Run)in Val;injection Val as <-;exact Own.
- rewrite Mem in Val by(intro E;exact(Ne(node_index_injective nodes i idx 8 cap Room ltac:(lia) Ix ltac:(lia) E))).
exact(Alloc i v I Tag Val).
Qed.
End Qz15f7.

Module Qz15f8.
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
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1a0.
Import Qz195 Qz19a Qz9ac Qz760 Qz763 Qz764 Qz768 Qz769 Qzd8e Qzd92 Qz76f Qzdb4 Qz76c Qzdad.
Import Qz197 Qz198 Qz82c Qz15f4 Qz512 Qz514 Qz53d Qz1bd Qz191 Qze37 Qz522 Qz541 Qz1b7.

Open Scope N_scope.

(* The value lemmas for the internal half of an insertion. *)
Lemma internal_tag_word nodes idx bit:
initialized_word internal_fields nodes idx bit(node_field_word nodes idx(n2w 24))=fun old=>Word bit.
Proof.
apply functional_extensionality;intro old;cbn[initialized_word internal_fields].
match goal with|-context[decide(?a = ?a)]=>destruct(decide(a=a))as[_|Nq];[reflexivity|contradiction(Nq eq_refl)]end.
Qed.

(* htab_new_internal from the pool: the reused node gets tag d (not the leaf bits); nothing else
   in the node array changes, nor the header below offset 72. *)
Theorem pool_internal_terminals {F}(s t:state 64 F) tab nodes order cap free successor bit bits next owns ret:
array_ranges tab nodes order cap ->w2n free<=cap ->w2n next<=cap+1 ->bit<>bits ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 72 free ->free<>n2w 0 ->valid_field s nodes free 0 successor ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns /\
memory t(node_field_word nodes free(n2w 24))=Word bit /\
(forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(node_field_word nodes i(n2w o))=memory s(node_field_word nodes i(n2w o))) /\
(forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros R Ix Nx NB C T Bit Head NZ Link Ns Run Alloc.
destruct(recycled_internal_effect s t tab nodes free successor bit ret C T Bit Head NZ Link Ns Run)as(_ & _ & Mem).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Tag24:memory t(node_field_word nodes free(n2w 24))=Word bit)by(rewrite Mem,internal_tag_word;reflexivity).
assert(Keep:forall a,~internal_cells nodes free a ->a<>(tab+n2w 72)%w ->memory t a=memory s a).
{ intros a Na Nh;rewrite Mem,initialized_word_elsewhere by exact Na;destruct(decide(a=(tab+n2w 72)%w));[contradiction|reflexivity]. }
assert(Others:forall i o,w2n i<=cap ->i<>free ->o<32 ->memory t(node_field_word nodes i(n2w o))=memory s(node_field_word nodes i(n2w o))).
{ intros i o Ib Ne O;apply Keep.
- intros(k & In & E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(N.eq_dec o k)as[->|D].
+ exact(Ne(node_index_injective nodes i free k cap Room Ib Ix Kb E)).
+ exact(node_offsets_distinct nodes i free o k O Kb D E).
- intro E;exact(header_not_node tab nodes order cap 72 i o R ltac:(lia) Ib O(eq_sym E)). }
assert(Hdr:forall off,off<72 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Off;apply Keep.
- intros(k & In & E);cbn in In.
assert(Kb:k<32)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
exact(header_not_node tab nodes order cap off free k R ltac:(lia) Ix Kb E).
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact(conj Tag24(conj Others Hdr))].
intros i v I Tag Val.
destruct(classical_dec(i=free))as[->|Ne].
- exfalso;unfold node_link in Tag;rewrite Tag24 in Tag;injection Tag as E;exact(NB E).
- unfold node_link in Tag,Val;rewrite Others in Tag,Val by(first[lia|exact Ne]).
exact(Alloc i v I Tag Val).
Qed.

(* insertion_relink writes only link words (offsets 0, 8, 16) and the root slot; the +8 words it
   writes belong to ni and p. *)
Lemma relink_cell_cases tab nodes order cap ni nl n p(i w:word 64) o:
array_ranges tab nodes order cap ->w2n i<=cap ->o<32 ->o<>0 ->o<>16 ->
List.In(node_field_word nodes i(n2w o),w)(relink_word_pairs tab nodes ni nl n p) ->
o=8 /\(node_field_word nodes ni(n2w 8)=node_field_word nodes i(n2w 8) \/node_field_word nodes p(n2w 8)=node_field_word nodes i(n2w 8)).
Proof.
intros R Ib O O0 O16 H;unfold relink_word_pairs in H;cbn[List.In]in H.
assert(D0:forall x,node_field_word nodes x(n2w 0)<>node_field_word nodes i(n2w o))
by(intros x;exact(node_offsets_distinct nodes x i 0 o ltac:(lia) O ltac:(lia))).
assert(D16:forall x,node_field_word nodes x(n2w 16)<>node_field_word nodes i(n2w o))
by(intros x;exact(node_offsets_distinct nodes x i 16 o ltac:(lia) O ltac:(lia))).
assert(D8:forall x,o<>8 ->node_field_word nodes x(n2w 8)<>node_field_word nodes i(n2w o))
by(intros x Ne;exact(node_offsets_distinct nodes x i 8 o ltac:(lia) O ltac:(lia))).
assert(H56:(tab+n2w 56)%w<>node_field_word nodes i(n2w o))
by exact(header_not_node tab nodes order cap 56 i o R ltac:(lia) Ib O).
destruct H as[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]];apply(f_equal fst)in H;cbn[fst]in H;rename H into E.
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- contradiction(D0 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|left;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
- contradiction(H56 E).
- destruct(N.eq_dec o 8)as[->|Ne];[split;[reflexivity|right;exact E]|contradiction(D8 _ Ne E)].
- contradiction(D16 _ E).
Qed.

Theorem relink_terminals {F}(s t:state 64 F) tab nodes order cap ni nl n p bits next owns ret:
array_ranges tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->
memory s(node_field_word nodes ni(n2w 24))<>Word bits ->
(p=n2w 0 \/memory s(node_field_word nodes p(n2w 24))<>Word bits) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits next owns ->allocated_terminals t nodes bits next owns.
Proof.
intros R Nx Bi Bp Ni Pp T Read I L N P Run Alloc i v Iv Tag Val.
pose proof(insertion_relink_values s t tab nodes ni nl n p ret T Read I L N P Run)as Foot.
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n nodes+(cap+1)*32<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Ib:w2n i<=cap)by lia.
unfold node_link in Tag,Val.
assert(T24:memory s(node_field_word nodes i(n2w 24))=Word bits).
{ destruct(Foot(node_field_word nodes i(n2w 24)))as[Same|(w & _ & In)];[rewrite <-Same;exact Tag|].
destruct(relink_cell_cases tab nodes order cap ni nl n p i w 24 R Ib ltac:(lia) ltac:(lia) ltac:(lia) In)as(E & _);discriminate E. }
apply(Alloc i v Iv T24);unfold node_link.
destruct(Foot(node_field_word nodes i(n2w 8)))as[Same|(w & _ & In)];[rewrite <-Same;exact Val|].
destruct(relink_cell_cases tab nodes order cap ni nl n p i w 8 R Ib ltac:(lia) ltac:(lia) ltac:(lia) In)as(_ & [E|E]).
- pose proof(node_index_injective nodes ni i 8 cap Room Bi Ib ltac:(lia) E)as <-;contradiction(Ni T24).
- pose proof(node_index_injective nodes p i 8 cap Room Bp Ib ltac:(lia) E)as <-.
destruct Pp as[->|Pp];[change(w2n(n2w 0:word 64))with 0 in Iv;lia|contradiction(Pp T24)].
Qed.
End Qz15f8.

Module Qz15f9.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qzb4 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz510 Qz5a3.
Import Qz540 Qz517 Qz53f.
Import Qz197 Qz198 Qz199 Qz82c Qz82e Qz53d Qza0d Qze3b Qz1b7 Qze37 Qz15f4 Qz15f8.

(* insertion_internal: ni := htab_new_internal(t, d) from the frontier or the pool head, then the
   relink, keeps allocated_terminals with next moving to after_recycled_frontier. *)
Theorem internal_step_terminals {F}(s t:state 64 F) tab nodes order cap stride frontier rest nl n p d bits owns ret:
let ni:=second_node frontier rest in
array_ranges tab nodes order cap ->leaf_table_slot s tab 40 nodes ->
node_header s tab(pool_head rest)frontier cap stride ->
Forall(fun j:word 64=>0<w2n j<w2n frontier)rest ->pool_links s nodes rest ->
(forall j,w2n j<=cap ->memaddrs s(node_field_word nodes j(n2w 0))) ->
w2n frontier<=cap ->w2n(after_recycled_frontier frontier rest)<=cap+1 ->w2n ni<=cap ->w2n p<=cap ->d<>bits ->
(p=n2w 0 \/(p<>ni /\memory s(node_field_word nodes p(n2w 24))<>Word bits)) ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s nodes bits frontier owns ->allocated_terminals t nodes bits(after_recycled_frontier frontier rest)owns.
Proof.
intros ni R Ns Head Inside Links NodeDom Max Max' Bi Bp NB Pc C T D L N P Run Alloc.
change insertion_internal with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink)in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,D in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Te:has_word entry(strlit "t")tab)by reflexivity.
assert(Be:has_word entry(strlit "bit")d)by reflexivity.
assert(Ce:code entry=guest_table)by exact C.
assert(Ae:allocated_terminals entry nodes bits frontier owns)by exact Alloc.
assert(Ne:leaf_table_slot entry tab 40 nodes)by exact Ns.
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Step:id=ValWord ni /\allocated_terminals z nodes bits(after_recycled_frontier frontier rest)owns /\
memory z(node_field_word nodes ni(n2w 24))=Word d /\
(forall i o,w2n i<=cap ->i<>ni ->o<32 ->memory z(node_field_word nodes i(n2w o))=memory s(node_field_word nodes i(n2w o))) /\
leaf_table_slot z tab 40 nodes).
{ destruct(evaluate_invariants _ _ _ _ Call)as(Dz & _).
destruct rest as[|j tail].
- assert(UH:unused_node_header entry tab frontier(n2w cap)).
{ intros off w Case;apply Head;destruct Case as[E|[E|E]];[left|right;left|right;right;left];exact E. }
destruct(unused_internal_frame entry z tab nodes order frontier cap d id R Max Ce Te Be UH Ne Call)as(-> & TagL & HK & Old & _).
split;[reflexivity|split;[exact(internal_extends_terminal_values entry z tab nodes order frontier cap d bits _ owns R Max Ce Te Be UH Ne Ae NB Call)|]].
split;[exact TagL|split;[intros i o Ib Nei O;exact(Old i o Ib Nei O)|]].
destruct Ns as(Nd & Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|rewrite(HK 40 ltac:(lia));exact Nv].
- inversion Inside as[|? ? Jb _];subst.
destruct Links as(Jl & _).
assert(Jnz:j<>n2w 0)by(intro E;rewrite E in Jb;change(0<0<w2n frontier)in Jb;lia).
assert(Vf:valid_field entry nodes j 0(pool_head tail))by(split;[exact Jl|exact(NodeDom j ltac:(lia))]).
assert(S72:leaf_table_slot entry tab 72 j)by exact(Head 72 j(or_introl eq_refl)).
destruct(recycled_internal_effect entry z tab nodes j(pool_head tail)d id Ce Te Be S72 Jnz Vf Ne Call)as(-> & _ & _).
destruct(pool_internal_terminals entry z tab nodes order cap j(pool_head tail)d bits frontier owns _ R ltac:(lia) ltac:(cbn in Max';lia) NB Ce Te Be S72 Jnz Vf Ne Call Ae)
as(Az & Tz & Oz & Hz).
split;[reflexivity|split;[exact Az|split;[exact Tz|split;[exact Oz|]]]].
destruct Ns as(Nd & Nv);split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact Nd|unfold gas_cell;rewrite(Hz 40 ltac:(lia));exact Nv]. }
destruct Step as(-> & Az & Tz & Oz & Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "ni")ni)by apply bind_same.
assert(Lp:has_word pre(strlit "nl")nl)by(apply bind_other;[discriminate|exact L]).
assert(Np:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes))by exact(header_read_at pre tab 40 nodes Tp(proj1 Sz)(proj2 Sz)).
assert(NiT:memory pre(node_field_word nodes ni(n2w 24))<>Word bits)by(change(memory z(node_field_word nodes ni(n2w 24))<>Word bits);rewrite Tz;intro E;injection E as E;exact(NB E)).
assert(PT:p=n2w 0 \/memory pre(node_field_word nodes p(n2w 24))<>Word bits).
{ destruct Pc as[Z|(Pn & Pt)];[left;exact Z|right].
change(memory z(node_field_word nodes p(n2w 24))<>Word bits);rewrite Oz by(first[exact Bp|exact Pn|lia]);exact Pt. }
exact(relink_terminals pre fin tab nodes order cap ni nl n p bits(after_recycled_frontier frontier rest)owns ret R Max' Bi Bp NiT PT Tp Read Ip Lp Np Pp Tail Az).
Qed.

Import Qze1b Qze36 Qz15f3 Qze24 Qzdbe Qz568 Qza12 Qza0c Qze42 Qz1e Qz537 Qz569.
Import Parameters.
Import alignment.

(* The recycled pair: the pool head becomes the new leaf with an owned value, then the internal
   node and relink; allocated_terminals survives with next moving to after_recycled_frontier. *)
Theorem recycled_pair_terminals {F}(s t:state 64 F)r pos frontier live tag i rest root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits frontier owns ->allocated_terminals t ns bits(after_recycled_frontier frontier rest)owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay & Head & (Free & ND & All & Links) & Bal & Nx & Bound & (Index & _) & _).
inversion All as[|? ? [Ix Dead] Others];subst;change(0<w2n frontier<=cap)in Nx.
destruct Links as(Link & RestLinks).
pose proof Index as(R & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(Bi:w2n i<=cap)by lia.
assert(Inz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(Vf:valid_field s ns i 0(pool_head rest))by(split;[exact Link|exact(pool_node_domain s r i M Low Al R Bi)]).
change insertion_allocations with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal)in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact M.
assert(Te:has_word entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
destruct(recycled_leaf_layout entry z tab i(pool_head rest)frontier size(Qza12.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Inz Vf Bi Room Lay Call)
as(-> & _ & Hz & Layz).
destruct(recycled_leaf_old_records entry z tab i(pool_head rest)frontier size(Qza12.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Inz Vf Bi Room Lay Call)as(Old & _).
pose proof(recycled_leaf_terminals entry z tab i(pool_head rest)frontier size(Qza12.table_stride r)(array_keys a)ns ord pos cap w _ owns Me Te Ve Own Head Inz Vf Bi Room ltac:(lia) Lay Call)as Leafed.
rewrite <-word_mul_n2w in Leafed;specialize(Leafed Alloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Mp:mapped pre)by exact(mapped_preserved _ entry _ _ Call Me).
assert(Low1:forall j,w2n j<=cap ->j<>i ->forall o,o<32 ->memory pre(node_field_word ns j(n2w o))=memory s(node_field_word ns j(n2w o)))
by(intros j Jb Jn o O;exact(Old j o Jb Jn O)).
assert(Ins:Forall(fun j:word 64=>0<w2n j<w2n frontier)rest)by(eapply Forall_impl;[|exact Others];intros j(J & _);exact J).
assert(LinksP:pool_links pre ns rest).
{ apply(pool_links_frame s pre ns rest RestLinks);intros j J;rewrite Forall_forall in Others;destruct(Others j J)as(Jb & JD).
assert(Jn:j<>i)by(intro E;subst j;inversion ND as[|? ? Fresh _];subst;exact(Fresh J)).
assert(Jc:w2n j<=cap)by lia.
exact(Low1 j Jc Jn 0 ltac:(lia)). }
assert(Max':w2n(after_recycled_frontier frontier rest)<=cap+1).
{ destruct rest as[|j tail];unfold after_recycled_frontier.
- assert(F1:w2n frontier<=cap)by(destruct Nx;lia).
assert(F2:w2n frontier+1<dimword 64)by(unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia).
rewrite(frame_slot_offset frontier 1 F2);lia.
- destruct Nx as(_ & Nx2);lia. }
assert(Bni:w2n(second_node frontier rest)<=cap)by(destruct rest as[|j tail];[unfold second_node;destruct Nx;lia|inversion Ins as[|? ? Jb _];subst;unfold second_node;destruct Nx;lia]).
assert(NotLiveNi:~live(second_node frontier rest)).
{ destruct rest as[|j tail];cbn[second_node];[intro J;pose proof(Bound _ J);lia|inversion Others as[|? ? [_ JD] _];subst;exact JD]. }
assert(Pc:p=n2w 0 \/(p<>second_node frontier rest /\memory pre(node_field_word ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> & _)|(Alive & Less & _)];[left;reflexivity|right].
split;[intro E;apply NotLiveNi;rewrite <-E;exact Alive|].
assert(Pi:p<>i)by(intro E;apply Dead;rewrite <-E;exact Alive).
assert(E1:memory pre(node_field_word ns p(n2w 24))=memory s(node_field_word ns p(n2w 24)))by exact(Low1 p Bp Pi 24 ltac:(lia)).
destruct(Ord p Alive)as((Tp & _) & _);unfold node_link in Tp.
assert(E2:memory s(node_field_word ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2.
intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:leaf_table_slot pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(node_field_word ns j(n2w 0)))by(intros j Jb;exact(pool_node_domain pre r j Mp Low Al R Jb)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Lp:has_word pre(strlit "nl")i)by apply bind_same.
assert(Nq:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pq:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Cp:code pre=guest_table)by exact(proj1 Mp).
exact(internal_step_terminals pre fin tab ns ord cap(Qza12.table_stride r)frontier rest i n p d bits owns ret R Np Hz Ins LinksP NodeDom
Fc Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.

Import Qz51f Qz561.
(* The fresh pair: an empty pool, the new leaf at the frontier, then the internal node at
   frontier+1 and the relink; allocated_terminals reaches frontier+2. *)
Theorem fresh_pair_terminals {F}(s t:state 64 F)r pos frontier live tag root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier+1<=cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits frontier owns ->allocated_terminals t ns bits((frontier+n2w 1)+n2w 1)%w owns.
Proof.
intros a ns tab size ord cap bits Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc.
pose proof Row as(Lay & Head & _ & Bal & Nx & Bound & (Index & _) & _).
change(0<w2n frontier<=cap)in Nx.
pose proof Index as(R & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof R as(TR & NR & OR);pose proof(w2n_lt heap_limit)as HL.
change(dimword 64)with 18446744073709551616 in HL;change(w2n heap_limit)with 2952790016 in OR.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
assert(Fc:w2n frontier<=cap)by(destruct Nx;lia).
assert(Tn:w2n(tag n)<=w2n bits)by exact(proj1(proj2(Ord n Sub))).
assert(NB:d<>bits)by(intro E;rewrite E in Cut;lia).
assert(Bp:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
assert(F1:w2n(frontier+n2w 1)%w=w2n frontier+1)by(apply frame_slot_offset;unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia).
change insertion_allocations with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal)in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact M.
assert(Te:has_word entry(strlit "t")tab)by reflexivity.
assert(Ve:FLOOKUP(locals entry)(strlit "value")=Some(ValWord w))by reflexivity.
assert(We:has_word entry(strlit "value")w)by reflexivity.
destruct(in_capacity_leaf_layout entry z tab frontier size(Qza12.table_stride r)(array_keys a)ns ord pos cap(Word w)id Me Te Ve Head Fc Room Lay Call)
as(-> & _ & Hz & Layz).
destruct(unused_leaf_old_records entry z tab frontier size(Qza12.table_stride r)(array_keys a)ns ord pos cap(Word w)_ Me Te Ve Head Fc Room Lay Call)as(Old & _).
pose proof(leaf_extends_terminal_values entry z tab frontier size(Qza12.table_stride r)(array_keys a)ns ord pos cap w(ValWord frontier)owns Me Te We Head Fc Room Lay)as Leafed.
rewrite <-word_mul_n2w in Leafed;specialize(Leafed Alloc Own Call).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Mp:mapped pre)by exact(mapped_preserved _ entry _ _ Call Me).
assert(Max':w2n(after_recycled_frontier(frontier+n2w 1)%w [])<=cap+1)
by(unfold after_recycled_frontier;rewrite frame_slot_offset by(rewrite F1;unfold cap,a in *;change(dimword 64)with 18446744073709551616;lia);rewrite F1;lia).
assert(Bni:w2n(second_node(frontier+n2w 1)%w [])<=cap)by(unfold second_node;lia).
assert(Pc:p=n2w 0 \/(p<>second_node(frontier+n2w 1)%w [] /\memory pre(node_field_word ns p(n2w 24))<>Word bits)).
{ destruct Path as[(-> & _)|(Alive & Less & _)];[left;reflexivity|right].
pose proof(Bound _ Alive)as Pb.
split;[unfold second_node;intro E;rewrite E,F1 in Pb;lia|].
assert(Pf:p<>frontier)by(intro E;rewrite E in Pb;lia).
assert(E1:memory pre(node_field_word ns p(n2w 24))=memory s(node_field_word ns p(n2w 24)))by exact(Old p 24 Bp Pf ltac:(lia)).
destruct(Ord p Alive)as((Tp & _) & _);unfold node_link in Tp.
assert(E2:memory s(node_field_word ns p(n2w 24))=Word(tag p))by exact Tp.
rewrite E1,E2;intro E;injection E as E;rewrite E in Less;lia. }
assert(Np:leaf_table_slot pre tab 40 ns)by exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layz))))))))).
assert(NodeDom:forall j,w2n j<=cap ->memaddrs pre(node_field_word ns j(n2w 0)))by(intros j Jb;exact(pool_node_domain pre r j Mp Low Al R Jb)).
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d)by(apply bind_other;[discriminate|exact D]).
assert(Lp:has_word pre(strlit "nl")frontier)by apply bind_same.
assert(Nq:has_word pre(strlit "n")n)by(apply bind_other;[discriminate|exact N]).
assert(Pq:has_word pre(strlit "p")p)by(apply bind_other;[discriminate|exact P]).
assert(Fc1:w2n(frontier+n2w 1)%w<=cap)by lia.
assert(Cp:code pre=guest_table)by exact(proj1 Mp).
exact(internal_step_terminals pre fin tab ns ord cap(Qza12.table_stride r)(frontier+n2w 1)%w [] frontier n p d bits owns ret R Np Hz
(Forall_nil _)I NodeDom Fc1 Max' Bni Bp NB Pc Cp Tp Dp Lp Nq Pq Tail Leafed).
Qed.
End Qz15f9.

Module Qz15fa.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz55a.
Import Qze24 Qze50 Qze29 Qza12 Qza0c.
Import Qz82c Qz197 Qz15f7 Qz15f9 Qze4e Qze4f Qz583 Qz5bd Qz569 Qz568 Qze3b.

(* A new key: dispatch to the fresh or recycled pair. *)
Theorem split_terminals {F}(s t:state 64 F)r pos frontier live tag slots root n p d w ret owns:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in
let cap:=array_capacity a in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
allocated_terminals s ns bits frontier owns ->allocated_terminals t ns bits(allocated_frontier frontier slots)owns.
Proof.
intros a ns tab size cap bits Low Al Pos Row Room Sub Path Cut M T D V Own N P Run Alloc.
destruct slots as[|i rest].
- assert(Pair:w2n frontier+1<=cap)by(pose proof(Room eq_refl)as R2;lia).
exact(fresh_pair_terminals s t r pos frontier live tag root n p d w ret owns Low Al Pos Row Pair Sub Path Cut M T D V Own N P Run Alloc).
- exact(recycled_pair_terminals s t r pos frontier live tag i rest root n p d w ret owns Low Al Pos Row Sub Path Cut M T D V Own N P Run Alloc).
Qed.

(* set_comparison on a reusable row: an existing key is overwritten (next unchanged); a new key
   is inserted as a fresh or recycled pair (next moves to allocated_frontier). *)
End Qz15fa.

Module Qz15fb.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qze51 Qz5bd Qze24 Qze3b Qze29 Qza12 Qza0c.
Import Qz82c Qz15fa Qze4e Qz1e.
Import Qz834 Qze50 Qze4f Qz15f7 Qz583.

Definition valued_nongrowing_result {F}(s:state 64 F)r pos frontier live tag slots root owns:=
nongrowing_set_result s r pos frontier live tag slots root /\owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w owns.

Lemma valued_result_frame {F}(s t:state 64 F)r pos frontier live tag slots root owns:
state_frame t=state_frame s ->valued_nongrowing_result s r pos frontier live tag slots root owns ->valued_nongrowing_result t r pos frontier live tag slots root owns.
Proof.
intros Fr[N O];split;[destruct N as[Old|(p & d & New)]|].
- left;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)Old).
- right;exists p,d;exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)New).
- change(owned_terminal_table(state_frame t)(table_address r)(n2w(table_bytes r)*n2w 8)%w owns);rewrite Fr;exact O.
Qed.

Lemma row_owned_terminals {F}(s:state 64 F)r pos next live tag slots root bits owns:
linked_row_at s r pos next live tag slots root ->allocated_terminals s(array_nodes(table_arrays_at r))bits next owns ->
owned_terminal_table s(table_address r)bits owns.
Proof.
intros Row A;pose proof Row as(Lay & Head & _);pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists(array_nodes(table_arrays_at r)),next;split;[exact Ns|split;[exact(Head 64 next(or_intror(or_introl eq_refl)))|exact A]].
Qed.

(* set_comparison with the row layout and the owned terminals taken from the same branch. *)



(* Non-growing valued htab_set with layout and owned terminals from the same branch. *)
End Qz15fb.

Module Qz15fc.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817 Qzdff.
Import Qzf26.
Import Qz82c Qz834 Qz15f5 Qz15f6 Qz15fb.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma row_records {F}(s:state 64 F)r pos next live tag slots root bits owns:
linked_row_at s r pos next live tag slots root ->owned_terminal_table s(table_address r)bits owns ->
allocated_terminals s(array_nodes(table_arrays_at r))bits next owns.
Proof.
intros Row(ns0 & next0 & [_ A40] & [_ A64] & Rows);pose proof Row as(Lay & Head & _);pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & [_ N40] & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as[_ N64].
rewrite N40 in A40;rewrite N64 in A64;injection A40 as <-;injection A64 as <-;exact Rows.
Qed.

(* Valued htab_set on a truncate_row: the public row result of public_set_relative_key, and an
   owned value keeps every allocated terminal's value word owned. *)
End Qz15fc.

Module Qz15fd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15e7 Qz15e2 Qz847 Qzc45 Qzc42 Qza0c Qza12 Qzd81 Qzdff Qza0f Qz822 Qz1bd Qz9b Qzd Qzb Qz1e Qzf Qz7da Qz844 Qza0 Qz848 Qz30f Qz89e Qz1d0 Qz819 Qz96 Qz1a0 Qz1dd Qz1e3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15e8 Qz15e9 Qz15e4 Qz7b2 Qz7f2.
Import Qz15eb Qz15ec Qz15d8.
Import Qz824 Qz15d9 Qz15cf.
Import Qz15da Qz82b Qz1029 Qz12f2 Qz15ed.
Import Permutation.
Import Qz15f0 Qz15ef Qz19a Qz195.
Import Qz15f1 Qz15e5 Qza0f Qz1c0.
Import lemmas.
Import Qz525 Qz821 Qz524 Qz19a Qz19f.
Import Qzdf4 Qzdee Qzd6c Qzdba Qzd71 Qz12c Qz3c6.

Import Qz15f2.
Import Qze24 Qze32 Qz15fc Qz834 Qz82c.
Definition registered_storage_table (sources:list table_instance) (v:word64):=exists src,List.In src sources /\table_address src=v /\table_bytes src=32.
Lemma indexed_values_of_terminals {F}(s:state 64 F)hp r sources:
truncate_row s hp r ->
owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w(registered_storage_table sources) ->
indexed_inner_values s r sources.
Proof.
intros (Ready & Shape) Owned i count leaf v Count Lt Slot Value.
destruct Shape as[Empty|(pos & next & live & tag & slots & root & Pos & Row)].
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & _ & Bound & Rows).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & C) & _);rewrite(proj2 Count)in C;injection C as <-.
destruct Rows as[(E & _)|(Pos & root & tag & Index & _)];[rewrite E in Lt;change(w2n i<0)in Lt;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Live & _) & _).
unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as <-;specialize(Bound _ Live);change(0<0<w2n next)in Bound;lia.
- pose proof(row_records s r pos next live tag slots root _ _ Row Owned)as Records.
destruct Row as(_ & _ & _ & _ & _ & Bound & (Index & _ & Entries) & _).
destruct Index as(_ & _ & _ & (_ & C) & _ & _ & _ & (Tree & _) & _).
rewrite(proj2 Count)in C;injection C as <-.
destruct(Entries i Lt)as(j & Select & Live & Tag & _);rewrite Slot in Select;injection Select as <-.
apply(Records leaf v (Bound _ Live));[rewrite <-Tag;exact(proj1(proj1(Tree _ Live)))|exact Value].
Qed.
End Qz15fd.

Module Qz15fe.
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
Import alignment.
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz1d0 Qz1dd Qz7b0 Qz15 Qza0.
Import Qz7d6 Qz3c6 Qz7e9 Qz7e7 Qz847 Qz81f Qz818 Qz81e Qz819 Qz81b Qz5bd Qz82b Qz834 Qz838 Qz80b Qz19f.
Import Qz1430 Qz10c5 Qz10c4 Qz1539 Qz1e Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The builder storage-table invariant: the table is protected from a set of heap regions
   (the saved packet, every row's list header, every list's data block), and each row's value
   is a list whose header region is protected. *)
Definition storage_table_state {F}(s:state 64 F) heap tab(regions:word 64->N->Prop):=
empty_owned_table s heap tab 32 32 regions \/
(owned_heap_table s heap tab 32 32(separated_segments regions tab 32) /\
owned_terminal_table s tab(n2w 32*n2w 8)%w(fun l=>regions l 24)).
Definition regions_below(regions:word 64->N->Prop)(heap:word 64):=
forall base bytes,regions base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap.
Definition list_data_owned {F}(s:state 64 F) out(regions:word 64->N->Prop):=
forall l data used slots,regions l 24 ->separated_builder_list s out l data used slots 40 ->regions data(slots*40).







(* The invariant at the remove_storage_write lookup gives removal_table_sites. *)






(* Growth: htab_set(t, key, l) keeps the invariant when the stored list header is protected. *)
End Qz15fe.

Module Qz15ff.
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
Import alignment.
Import Qzf Qzd Qzb Qz12c Qz96 Qz9b Qz195 Qz197.
Import Qz847 Qz81f Qz818 Qz81e Qz819 Qz81b Qz5bd Qz834 Qz82c Qz838 Qz83c Qz1c0 Qz5be Qz5b4 Qz15fe.

Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Allocation above the heap pointer: memory below it is unchanged, and blocks allocated at or
   above it can join the protected regions. *)

Lemma widen_segments {F}(s:state 64 F) tab ks ns ord pos size stride cap(heap:word 64)(R R':word 64->N->Prop):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments R tab stride ks ns ord cap ->(forall b len,R' b len ->R b len \/w2n heap<=w2n b) ->
separated_segments R' tab stride ks ns ord cap.
Proof.
intros L E S W b len Rb;destruct(W b len Rb)as[Old|High];[exact(S b len Old)|].
pose proof(table_segments_fit s tab ks ns ord pos size stride cap heap L E)as Fit.
unfold table_outside_segment,segment_apart.
pose proof(Fit tab 88 (or_introl(conj eq_refl eq_refl))).
pose proof(Fit ks((cap+1)*stride)(or_intror(or_introl(conj eq_refl eq_refl)))).
pose proof(Fit ns((cap+1)*32)(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))).
pose proof(Fit ord((cap+1)*8)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
repeat split;right;lia.
Qed.
End Qz15ff.
