From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0011 ProofBatch0001 ProofBatch0044 ProofBatch0027 ProofBatch0006 ProofBatch0002 ProofBatch0013 ProofBatch0014 ProofBatch0004 ProofBatch0053 ProofBatch0054 ProofBatch0007 ProofBatch0010 ProofBatch0055 ProofBatch0023 ProofBatch0030 ProofBatch0012 ProofBatch0036 ProofBatch0035 ProofBatch0024 ProofBatch0009 ProofBatch0056 ProofBatch0069 ProofBatch0057 ProofBatch0041 ProofBatch0003 ProofBatch0039 ProofBatch0065 ProofBatch0045 ProofBatch0031 ProofBatch0064 ProofBatch0051 ProofBatch0029 ProofBatch0040 ProofBatch0037 ProofBatch0038 ProofBatch0043 ProofBatch0028 ProofBatch0052 ProofBatch0048 ProofBatch0063 ProofBatch0058 ProofBatch0025 ProofBatch0066 ProofBatch0034 ProofBatch0062 ProofBatch0061 ProofBatch0060 ProofBatch0059 ProofBatch0049 ProofBatch0067 ProofBatch0050 ProofBatch0008 ProofBatch0032 ProofBatch0005 ProofBatch0026 ProofBatch0033 ProofBatch0042 ProofBatch0016.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.

Module Qz1580.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qze93 Qz1576.
Import Qz157d Qz157f Qzf09.
Definition catalog_interval {F}(origin s:state 64 F)ev rec lo:=
startup_stack s ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma catalog_interval_data {F}(origin s t:state 64 F)ev rec lo:
memory_globals t=memory_globals s ->catalog_interval origin s ev rec lo ->catalog_interval origin t ev rec lo.
Proof.
intros D (St & K & W);split;[exact(startup_stack_data s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem dispatch_frame_interval {F}(s t:state 64 F)ev rec op lo:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
catalog_interval s z ev rec lo) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem dispatch_frame_from_catalog {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
swap_catalog_state s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(dispatch_frame_interval s t ev rec op 0 Fetch M Fr Low Gap St
(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a))) Run)
as(Seen & Keys & W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.

Theorem swap_byte_catalog {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec (n2w b) Fetch M Fr Low Gap St).
intros z r Run Good;exact(swap_dispatch_catalog b s (dispatch_entry s(n2w b)) z ev rec r Range
eq_refl M Fr (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Good).
Qed.
End Qz1580.

Module Qz1581.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Lemma catalog_pc_store {F}(origin s t:state 64 F)ev rec a e r:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
swap_catalog_state origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
swap_catalog_state origin t ev rec.
Proof.
intros Fr A Width ((V & C & B & Stack) & Keys & Words) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import Qzf31 Qz4f5.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>swap_catalog_state origin x ev rec).
Lemma checked_catalog_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(swap_catalog_data origin x y ev rec E)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(swap_catalog_phrase origin q x t ev rec fuel r Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (stack_call_catalog_observation root start origin ev rec M Fr) M fuel site f args Write Here).
Qed.
End Regions.
Theorem jump_body_catalog {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->swap_catalog_state origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->swap_catalog_state origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(checked_catalog_regions _ s origin ev rec jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(catalog_pc_store origin x y ev rec _ _ res Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz1581.

Module Qz1582.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import extra.
Import Qz18 Qz1e Qz473 Qz55.
Import Qz1581 Qzf33 Qz157d Qz1580 Qze93 Qz1576 Qzed.
Lemma nullary_catalog_dispatch {F}(s t:state 64 F)op f p (P:state 64 F->Prop) r:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros(cost & Route) Look Op M Move Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Move u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.

Local Transparent dispatcher guest_table.
Definition jump_byte (conditional:bool):N:=if conditional then 87 else 86.
Definition jump_name (conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma jump_route_entry conditional:
(exists cost,dispatch_route (n2w(jump_byte conditional)) dispatcher=Some(cost,Some(nullary_leaf(jump_name conditional)))) /\
lookup_code guest_table (jump_name conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem jump_frame_catalog {F} conditional(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(n2w(jump_byte conditional)))in *.
destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>swap_catalog_state s x ev rec) r Route Look eq_refl M
(fun x y=>swap_catalog_data s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(jump_body_catalog conditional s (set_locals FEMPTY(dec_clock en)) t' ev rec out
M Fr (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz1582.

Module Qz1583.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz1577 Qz1576 Qze93.
Import Qzf34 Qzf36.
Theorem calldata_suffix_catalog_footprint {F}(s t:state 64 F)ev rec hp r:
mapped s ->frame_record ev ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr (V & C & B & Stack) Hp Hi Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(stack_phrase_catalog_footprint calldata_push_end u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(startup_stack_data z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n heap_limit)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qz1583.

Module Qz1584.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz1577 Qz1576 Qze93.
Import Qzf34 Qzf36.
Import Qz1583 Qzf37 Qz60c Qzf31 Qz4f5.
Definition heap_stack_observation {F}(origin x:state 64 F) ev rec (hp:word 64):=
startup_stack x ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma heap_stack_observation_data {F}(origin x y:state 64 F) ev rec hp:
memory_globals y=memory_globals x ->heap_stack_observation origin x ev rec hp ->heap_stack_observation origin y ev rec hp.
Proof.
intros Same (S & K & W);split;[exact(startup_stack_data x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem calldata_body_catalog {F}(s t:state 64 F) ev rec hp r:
mapped s ->frame_record ev ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_calldataload,s)=(r,t) ->launch_flow r ->heap_stack_observation s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=function_body guestFn_op_calldataload)in *.
set(P:=fun x=>heap_stack_observation s x ev rec hp).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y E _ _;exact(heap_stack_observation_data s x y ev rec hp E)).
assert(Join:forall x y,P x ->heap_stack_observation x y ev rec hp ->P y).
{ intros x y(_ & K & W)(Sy & Ky & Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,stack_catalog_observation x ev rec y ->heap_stack_observation x y ev rec hp).
{ intros x y(S & K & W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n heap_limit)with scratchStart in Hi;lia]]. }
refine(framed_invariant_check root s P Move _ _ _ _ M root Qzf37.calldata_load_checked s r t
(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+ unfold ProofBatch0057.Qzf37.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite(proj1(proj2 L)) by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(Qzf37.calldata_suffix_exits x z E)].
apply(calldata_suffix_catalog_footprint x z ev rec hp (Some o)(path_mapped _ _ _ _ M At) Fr (proj1 L) Hx Hi E);destruct o;exact Good || contradiction.
+ apply Short;exact(stack_phrase_catalog_footprint q x z ev rec 2 out Chk (path_mapped _ _ _ _ M At) Fr (proj1 L) E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
refine(heap_stack_observation_data s x z ev rec hp _ L). exact(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z out (proj1 Mx) E).
+ refine(checked_function_invocation root s P Move stack_effect _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(stack_call_catalog_observation root s x ev rec M Fr site' g argv C H' x body ls rt out z At
(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter E Good).
Qed.
End Qz1584.

Module Qz1585.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import extra.
Import Qz18 Qz1e Qz473 Qz55.
Import Qz1581 Qzf33 Qz157d Qz1580 Qze93 Qz1576 Qzed.
Import Qz1584 Qz1582 Qz157b Qzf34 Qz4f Qz159.
Local Transparent dispatcher guest_table.
Lemma calldata_route_entry:
(exists cost,dispatch_route (n2w 53) dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))) /\
lookup_code guest_table (strlit "op_calldataload") (@nil(panSem.v 64))=Some(function_body guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem calldata_frame_catalog {F}(s t:state 64 F)ev rec hp:
eval s frame_opcode_fetch=Some(ValWord(n2w 53)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(heap_dispatch_frame_catalog s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=dispatch_entry s(n2w 53))in *;destruct calldata_route_entry as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>heap_stack_observation s x ev rec hp) r Route Look eq_refl M
(fun x y=>heap_stack_observation_data s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(calldata_body_catalog (set_locals FEMPTY(dec_clock en)) t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz1585.

Module Qz1586.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1305 Qz1307.
Lemma indexed_swap_positions_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(indexed_stack_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(stack_swap_indexed_return en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
End Qz1586.

Module Qz1587.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Definition swap_limit (key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition extended_swap_guard key:=Cmp Lower (gas_load(strlit "ev")16)(swap_limit key).
Definition positioned_swap_call (a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition extended_swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition guarded_swap_suffix key a b:prog 64:=Seq(If(extended_swap_guard key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(positioned_swap_call a b)extended_swap_end).
Theorem indexed_guarded_swap {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(indexed_stack_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(indexed_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(indexed_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(indexed_stack_phrase_flow extended_swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qz1587.

Module Qz1588.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Definition decoded_slot:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma decoded_slot_bound {F}(s:state 64 F)w:has_word s(strlit "x")w ->
exists n,eval s decoded_slot=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[decoded_slot eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma decode_single_returns_byte {F}(s t:state 64 F)w v:has_word s(strlit "x")w ->
evaluate(function_body guestFn_decode_single,s)=(Some(panSem.Return v),t) ->
exists n,v=ValWord n /\w2n n<256.
Proof.
intros X Run;destruct(decoded_slot_bound s w X)as(n & Decoded & Bound).
cbn[function_body guestFn_decode_single body]in Run;fold decoded_slot in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as <- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_ && _)%bool in Run|];discriminate.
Qed.
End Qz1588.

Module Qz1589.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Definition swapn_suffix:=guarded_swap_suffix(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition swapn_decode:=DecCall(strlit "n") One (strlit "decode_single")[Var Local(strlit "imm")]swapn_suffix.
Theorem swapn_decode_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(indexed_guarded_swap x last ev rec (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End Qz1589.

Module Qz158a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Import Qz1589 Qzef.
Definition swapn_read:=DecCall(strlit "imm") One (strlit "code_imm")[]swapn_decode.
Theorem swapn_read_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(swapn_decode_indexed x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem op_swapn_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_indexed x t ev rec r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Charge M) Fr (indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End Qz158a.

Module Qz158b.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qzdf Qz912 Qz4a.
Open Scope N_scope.

Definition byte_return_expr (e:exp 64) :=
match e with panLang.LoadByte _ => true | panLang.Const w => w2n w <? 256 | _ => false end.
Lemma code_immediate_byte {F}(s t:state 64 F)v:
evaluate(function_body guestFn_code_imm,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n w<256.
Proof.
apply (@all_returns_sound F byte_return_expr (fun v=>exists w,v=ValWord w /\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[byte_return_expr]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as <-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply loaded_value_small;exact Read.
Qed.

Definition exchange_positions (imm:word 64):word 64 * word 64 :=
let k:=word_xor imm (n2w 143) in
let q:=word_lsr k 4 in let r:=word_and k(n2w 15) in
if w2n q <? w2n r then ((q+n2w 1)%w,(r+n2w 1)%w)
else ((r+n2w 1)%w,(n2w 29-q)%w).
Definition exchange_position_check i :=
let '(a,b):=exchange_positions(n2w(N.of_nat i)) in
(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb exchange_position_check (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma exchange_positions_bounded (imm:word 64):
w2n imm<256 ->let '(a,b):=exchange_positions imm in w2n a<=16 /\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with (x:=N.to_nat(w2n imm)) in All.
- unfold exchange_position_check in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(exchange_positions imm);apply andb_true_iff in All as(A & B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End Qz158b.

Module Qz158c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Import Qze4.
Definition exchange_suffix:=guarded_swap_suffix(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition exchange_max:=DecCall(strlit "mx") One (strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]exchange_suffix.
Theorem exchange_max_indexed {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(indexed_guarded_swap x last ev rec (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End Qz158c.

Module Qz158d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Import Qze4.
Import Qz158b Qz158c.
Definition exlocal (k:mlstring):exp 64:=Var Local k.
Definition exinc (k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition exchange_assign (a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition exchange_branch:prog 64:=
If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r")))
(exchange_assign(exinc(strlit "q"))(exinc(strlit "r")))
(exchange_assign(exinc(strlit "r"))exsub).
Lemma assigned_pair {F}(s t:state 64 F)a b i j:
eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s |+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->
evaluate(exchange_assign a b,s)=(None,t) ->
state_frame t=state_frame s /\has_word t(strlit "n")i /\has_word t(strlit "m")j.
Proof.
intros A B Run;unfold exchange_assign in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as <-;repeat split;reflexivity.
Qed.
Lemma exinc_value {F}(s:state 64 F)k v:has_word s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma exchange_branch_positions {F}(s t:state 64 F)q r:
has_word s(strlit "q")q ->has_word s(strlit "r")r ->evaluate(exchange_branch,s)=(None,t) ->
let '(i,j):=if w2n q<?w2n r then ((q+n2w 1)%w,(r+n2w 1)%w) else ((r+n2w 1)%w,(n2w 29-q)%w) in
state_frame t=state_frame s /\has_word t(strlit "n")i /\has_word t(strlit "m")j.
Proof.
intros Q R E;unfold exchange_branch in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(exchange_assign(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(assigned_pair s t _ _ _ _ (exinc_value s _ _ Q) _ E).
intros u Loc;apply exinc_value;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(exchange_assign(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(assigned_pair s t _ _ _ _ (exinc_value s _ _ R) _ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End Qz158d.

Module Qz158e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Import Qze4.
Import Qz158b Qz158c.
Import Qz158d.
Definition exchange_selected:=Seq exchange_branch exchange_max.
Theorem exchange_selected_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow exchange_branch s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_indexed x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (indexed_stack_transfer s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live) Run Flow).
Qed.
End Qz158e.

Module Qz158f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Import Qze4.
Import Qz158b Qz158c.
Import Qz158d.
Import Qz158e.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition exchange_locals:prog 64:=Dec(strlit "k") One exk(Dec(strlit "q") One exq(Dec(strlit "r") One exr(Dec(strlit "n") One (panLang.Const(n2w 0))(Dec(strlit "m") One (panLang.Const(n2w 0))exchange_selected)))).
Lemma ex_word_declaration {F}(s t:state 64 F)key e p w r:
eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->
exists u,evaluate(p,set_var key (ValWord w)s)=(r,u) /\state_frame t=state_frame u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key (ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s |+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as <- <-;exists u;auto.
Qed.
Theorem exchange_locals_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(indexed_stack_transfer t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(exchange_selected_indexed s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl (indexed_stack_transfer s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) E5 Flow).
Qed.
End Qz158f.

Module Qz1590.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qz1586 Qz1305.
Import Qz1587 Qz1588 Qz4f5 Qze72.
Import Qz1589 Qzef.
Import Qz158b Qz158f.
Definition exchange_guard:prog 64:=match function_body guestFn_op_exchange with Seq _ (DecCall _ _ _ _ (Seq g _))=>g|_=>panLang.Skip end.
Definition exchange_decode:=Seq exchange_guard exchange_locals.
Lemma exchange_decode_indexed {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(indexed_stack_phrase_flow exchange_guard s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_indexed s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition exchange_read:=DecCall(strlit "imm") One (strlit "code_imm")[]exchange_decode.
Theorem exchange_read_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_stack_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(exchange_decode_indexed x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small (indexed_stack_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- indexed_stack_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem op_exchange_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_indexed x t ev rec r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ Charge M) Fr (indexed_stack_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End Qz1590.

Module Qz1591.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qze72 Qze6f Qze93 Qz54 Qz55 Qz18 Qz1e Qz4f5 Qze1 Qz3 Qz5 Qzde Qz4a Qzd4 Qz2c2 Qz8b1 Qz4b7 Qz477 Qz473 Qze6a Qze68 Qze6b Qz1b0 Qz1 Qz173 Qz81 Qzec Qz1587 Qz158a Qz1589 Qz1590 Qz158c Qz158f Qz158e Qz158d Qz158b Qz1588 Qze4 Qz4f0 Qz2c Qz2ea Qz1a9 Qzf07 Qzf06 Qz197 Qz8c Qze71 Qz40 Qz149 Qz31e Qz2ed.
Import Qzef Qz157a Qz3d2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma Same(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F) E)). Qed.
Theorem guarded_swap_preserves (x t:state 64 F)key a b i j mx r:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(Checked extended_swap_end u t r (or_introl eq_refl) (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem swapn_decode_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->P s ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(guarded_swap_preserves x last (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem swapn_read_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(swapn_decode_preserves x last imm res Mu Fr Nval (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.



Theorem exchange_max_preserves (s t:state 64 F)i j r:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(guarded_swap_preserves x last (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem exchange_selected_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Checked exchange_branch s x _ (or_intror(or_introl eq_refl)) M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_preserves x t _ _ r (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (Same s x E Live) Run Flow).
Qed.

Theorem exchange_locals_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(exchange_selected_preserves s5 t5 imm r M Fr Small eq_refl eq_refl (Same s s5 eq_refl Live) E5 Flow).
Qed.

Lemma exchange_decode_preserves (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Checked exchange_guard s x _ (or_intror(or_intror(or_introl eq_refl))) M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_preserves s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem exchange_read_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same last dst eq_refl)end.
exact(exchange_decode_preserves x last imm res Mu Fr Nval Small (Same u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.


End ExtendedSwaps.

Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma checked_swap_tail stmt s t r:In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Proof. intros [<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem op_swapn_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_preserves ev rec P Stack Data checked_swap_tail Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem op_exchange_preserves (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_preserves ev rec P Stack Data checked_swap_tail Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End ChargedExtendedSwaps.
End Qz1591.

Module Qz1592.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qz1305.
Lemma nullary_indexed_dispatch {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->
indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost & Route) Look Op M Live Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(indexed_stack_transfer u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qz1592.

Module Qz1593.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Lemma nullary_dispatch_frame {F}(s t:state 64 F)op f p r(P:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Frame (cost & Route) Look Op M Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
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
Import lemmas.
Import asm.
Import Parameters.
Import Qz1591 Qz1587 Qz1580 Qz157f Qz157d Qz1582 Qz1576 Qz17c Qz2c Qz1a9 Qz54 Qz477 Qze93 Qze1 Qz18 Qzd4 Qz3 Qz5 Qzde Qz4a Qz491 Qz48e Qz473 Qz1e Qzec Qz1b3 Qz1 Qz8b1 Qz40 Qz8c Qze6b Qz1592 Qz1593.
Import Qzed.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Lemma positioned_catalog_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
swap_catalog_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
swap_catalog_state origin t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(swap_catalog_data origin u (set_locals (locals s) u) ev rec eq_refl);exact(swap_positions_catalog_return origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ (swap_catalog_data origin s en ev rec eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Local Transparent dispatcher guest_table.
Definition extended_swap_byte (exchange:bool):N:=if exchange then 232 else 231.
Definition extended_swap_name (exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition extended_swap_body (exchange:bool):=if exchange then function_body guestFn_op_exchange else function_body guestFn_op_swapn.
Lemma extended_swap_route exchange:
(exists cost,dispatch_route (n2w(extended_swap_byte exchange)) dispatcher=Some(cost,Some(nullary_leaf(extended_swap_name exchange)))) /\
lookup_code guest_table (extended_swap_name exchange) (@nil(panSem.v 64))=Some(extended_swap_body exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with |-context[FLOOKUP guest_table ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP guest_table f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem extended_swap_frame {F} exchange(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(n2w(extended_swap_byte exchange)))in *.
destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>swap_catalog_state s x ev rec) r Route Look eq_refl M
(fun x y=>swap_catalog_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(Live:swap_catalog_state s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>swap_catalog_state s x ev rec) _ _ _ _ entry u out M Fr Live Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>swap_catalog_state s x ev rec) _ _ _ _ entry u out M Fr Live Body Flow)];
first [exact(fun x (h:swap_catalog_state s x ev rec)=>proj1 h)
|exact(fun x y=>swap_catalog_data s x y ev rec)
|exact(fun stmt x y=>swap_catalog_phrase s stmt x y ev rec)
|exact(fun x y=>positioned_catalog_call s x y ev rec)].
Qed.
End Qz1594.

Module Qz1595.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e Qz48f Qz491 Qz2b4 Qz2b2 Qz148 Qz48c Qzd4.
Import Qz492 Qz493.
Import asm.
Import Qz494 Qz489 Qz1 Qz42 Qzd1 Qz462.
Import Qz8c Qz149 Qzd3 Qz54 Qz473 Qz50.
Local Abbreviation guard_body:=(function_body guestFn_require_not_static).
Definition static_msg_flag:exp 64:=panLang.Load One (Op Add[frame_slot 112;panLang.Const(n2w 144)]).
Definition static_message {F}(s:state 64 F)ev msg flag:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w /\gas_cell s ev 112=panSem.Word msg /\
memaddrs s(msg+n2w 144)%w /\gas_cell s msg 144=panSem.Word flag /\flag<>n2w 0.
Lemma static_flag_read {F}(s:state 64 F)ev msg flag:
static_message s ev msg flag ->eval s static_msg_flag=Some(ValWord flag).
Proof.
intros(Ev & D & M & Dm & Cell & NZ);pose proof(frame_slot_read s ev 112 msg Ev D M)as Read.
unfold static_msg_flag;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One (word_add msg (word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold gas_cell in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma static_guard_exit {F}(s:state 64 F)ev msg flag:
static_message s ev msg flag ->
evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/
evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(static_flag_read _ _ _ _ S)as Read;destruct S as(_ & _ & _ & _ & _ & NZ).
assert(G:eval s(Cmp NotEqual static_msg_flag(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with (Seq(If(Cmp NotEqual static_msg_flag(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_ && _)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma nullary_lookup (f:mlstring)(body:prog 64):
FLOOKUP guest_table f=Some([],(body,One)) ->lookup_code guest_table f ([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with |-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem static_prefix_exit {F}(s t:state 64 F) ev msg flag tail r:
code s=guest_table ->static_message s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->finish_or_error r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\state_frame t=state_frame s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code guest_table(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply nullary_lookup;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(static_guard_exit (set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as <- <-;[split;reflexivity|contradiction].
Qed.
End Qz1595.

Module Qz1596.
Import Base Classical.
Import words.
Import panSem.
Import Qz378 Qz704 Qzf64 Qz3c9 Qz4a Qzde Qz1331.
Open Scope N_scope.
Import Qz1349.
Definition suspended_output_cells:=Qz1349.suspended_output_cells.
Definition suspended_output:=Qz1349.suspended_output.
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
End Qz1596.

Module Qz1597.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qze6f Qz1596 Qze91.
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
End Qz1597.

Module Qz1598.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qze6f Qz1596 Qze91.
Import Qz1597 Qze72 Qzf24 Qzf23 Qzf64.
Lemma suspended_location (parent child rec addr:word 64):frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros (_ & Roof & _) Gap Above [(i & [<-|[<-|[]]] & ->)|(i & [<-|[<-|[<-|[]]]] & ->)];
change(w2n parent+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem suspended_stack_push {F}(s t:state 64 F)child rec parent r:
mapped s ->frame_record child ->frame_record parent ->active_child s child ->placed_stack s child ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->bank_excludes_record s child rec ->
holds(suspended_output parent rec)(memory s) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
Rec Parent (base' & cap' & top' & B' & C' & Hi' & Below & Apart) Packet Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(suspended_location parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->away_stack_fields child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _ (memory s)(memory t));[|exact Packet]].
intros addr In;apply(returning_stack_push_frame s t child base cap sp rv M Fc Ev B S C Room (proj2 Limit) ltac:(pose proof(w2n_lt child);lia)Width Run).
* specialize(Loc addr In);unfold outside_interval;lia.
* exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia)Width Run)as(Keep & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(increase_capacity cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _ (memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
split;[apply(bank_exclusion_data s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz1598.

Module Qz1599.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qze6f Qz1596 Qze91.
Import Qz1597 Qze72 Qzf24 Qzf23 Qzf64.
Import Qz1598 Qze73 Qz8b6 Qz31e Qz68.
Lemma suspended_scalar_writes {F}(s t:state 64 F)child parent rec offsets:
frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep (base & cap & top & Base & Cap & Top & Order) Packet.
assert(Header:forall j,List.In j [8;232] ->gas_cell t child j=gas_cell s child j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;destruct(Fields i I)as(B & I8 & I232).
apply offset_equal in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _ (memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(suspended_location parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma suspended_slot_helper {F}(s t:state 64 F)f args p ls rt child rec parent r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s child ->frame_record child ->frame_record parent ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(suspended_scalar_writes s t child parent rec mark_safe_slots Fc Fp Gap Above).
- intros i [<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys (strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(preserves_key_sound _ 5 f ((proj1(forallb_forall _ _))K f (member_name_in _ _ Name)) vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(frame_slots_separate p en child _ _ addr (proj1 M) Ev(slot_globals_checked _ _ Globals)(slot_calls_checked _ _ Calls)Check Away)as Foot.
exact(run_memory_cell p en addr (proj1 M) Foot (_,_) (reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M)Enter) r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:
mapped s ->active_child s child ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(active_frame_read s child 16 M Fc Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame s t child sp rv Ev Read Run)as(G & H & W).
apply(suspended_scalar_writes s t child parent rec [16] Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(pop_exception_memory s t tag ex (proj1 M)Run)as Eq.
split;[exact(bank_exclusion_data s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz1599.

Module Qz159a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Lemma suspended_phrase_flow {F}stmt(s t:state 64 F)ev rec parent fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->startup_stack s ev rec ->bank_excludes_record s ev rec ->holds(suspended_output parent rec)(memory s) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->startup_stack t ev rec /\bank_excludes_record t ev rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>startup_stack x ev rec /\bank_excludes_record x ev rec /\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(startup_stack_data x y ev rec E S)|split;[exact(bank_exclusion_data x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) Init Run Flow).
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Bx & Px) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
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
- exact(suspended_slot_helper x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->;exact(suspended_pop (set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width);exact(suspended_stack_push (set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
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
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Definition suspended_stack_state {F}(s:state 64 F) child rec parent:=
startup_stack s child rec /\bank_excludes_record s child rec /\holds(suspended_output parent rec)(memory s).
Lemma stack_state_data {F}(s t:state 64 F) child rec parent:
memory_globals t=memory_globals s ->suspended_stack_state s child rec parent ->suspended_stack_state t child rec parent.
Proof.
intros Eq (Stack & Bank & P);split;[exact(startup_stack_data s t child rec Eq Stack)|split;[exact(bank_exclusion_data s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma suspended_exception {F}(s t:state 64 F)child rec parent err rv:
mapped s ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
suspended_stack_state s child rec parent ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->suspended_stack_state t child rec parent.
Proof.
intros M Fc Fp Gap Above ((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P) Err Run.
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t child rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
split;[exact(exception_stack_placement s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(suspended_output_frame s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i [8;232] ->gas_cell t child i=gas_cell s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply offset_equal in Eq;destruct I as[<-|[<-|[]]], J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt")) _ (exception_fn,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem suspended_stack_frame_call {F}(s t:state 64 F)child rec parent op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
suspended_stack_state s child rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above (Stack & Bank & P) Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->suspended_stack_state z child rec parent).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(suspended_phrase_flow leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t child rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
Qed.
End Qz159b.

Module Qz159c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150 Qz149 Qz3d2.
Import Qz159b Qz1598 Qz1596 Qz1597 Qz378 Qze93.
Lemma suspended_bank_store {F}(s t:state 64 F)ev rec parent base cap dst a e r:
frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->
eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
suspended_stack_state s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->
suspended_stack_state t ev rec parent /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width ((Ev & C & Empty & Stack) & Bank & P) E.
destruct Stack as(b & h & c & fp & top & B & H & K & Size & Limit & Floor & Fit & T & FpKey & FL & FT & Top).
rewrite Ptr in B;injection B as <-;rewrite Cap in K;injection K as <-.
destruct Bank as(b' & c' & top' & B & K & T' & Below & Apart).
rewrite Ptr in B;injection B as <-;rewrite Cap in K;injection K as <-;rewrite T in T';injection T' as <-.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia) ltac:(intros v Read;pose proof(Width v Read);lia) E)as(Gl & Keep).
assert(Header:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite (Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite (Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite (Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _ (memory s)(memory t));[|exact P];intros addr In.
pose proof(suspended_location parent ev rec addr Fp Gap Above In);apply Keep;unfold outside_interval;lia.
Qed.
Lemma suspended_swap_return {F}(s t:state 64 F)ev rec parent i j sp rv:
mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
suspended_stack_state s ev rec parent ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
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
assert(Bound:forall k,w2n k<w2n sp ->w2n(swap_pointer base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold swap_pointer;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct(suspended_bank_store s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA (Bound i Li) A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) Live WriteA)as(Lu & Pu & Cu).
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(suspended_bank_store u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB (Bound j Lj) B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA) Lu WriteB)as(Lz & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;exact Lz|discriminate End].
Qed.
End Qz159c.

Module Qz159d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz159b Qz159a Qz1596 Qze93 Qz1597.
Lemma suspended_stack_high_data {F}(s t:state 64 F)ev rec parent:
frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
suspended_stack_state s ev rec parent ->suspended_stack_state t ev rec parent.
Proof.
intros (Lo & Roof & _) (_ & RoofP & _) Gap Above Gl Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr [(i & I & ->)|(i & I & ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem suspended_immediate_suffix {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
suspended_stack_state s ev rec parent ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:suspended_stack_state u ev rec parent).
{ apply(suspended_stack_high_data s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
destruct Lu as(Stack & Bank & Packet);apply(stack_state_data z t ev rec parent (eq_trans End Last)).
apply(suspended_phrase_flow immediate_push_end u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good ||exact Logic.I.
Qed.
End Qz159d.

Module Qz159e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qz17c Qze93 Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9 Qz1b0.
Lemma suspended_immediate_body {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
suspended_stack_state s ev rec parent ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(suspended_phrase_flow (push_charge nbytes) s u ev rec parent 1 _ (push_charge_checked nbytes) M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(suspended_phrase_flow (push_charge nbytes) s u ev rec parent 1 _ (push_charge_checked nbytes) M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(suspended_immediate_suffix u t ev rec parent hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Fp Low Gap Above (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.
Theorem suspended_immediate_dispatch {F} b (s t:state 64 F)ev rec parent hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
suspended_stack_state s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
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
apply(stack_state_data u t ev rec parent End);exact(suspended_immediate_body en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem suspended_placed_byte_frame {F}(s t:state 64 F)ev rec parent hp b:
placed_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->frame_record parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->suspended_stack_state s ev rec parent ->
evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(suspended_stack_frame_call s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->suspended_stack_state z ev rec parent).
{ intros z r Run Good;exact(suspended_immediate_dispatch b en z ev rec parent hp r (conj A B) eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t ev rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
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
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qzf2b Qz12d4 Qz12d2 Qz12d6 Qzf09 Qz12d5.
Import Qz159b Qz159a Qz159c Qz159e Qz1b9 Qz1b0 Qzf0a Qzf2e.
Import Qz1595.
Definition static_guard_bytes:list N:=[85;93;240;245;255].
Definition guarded_leaf (f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma static_guard_routes b:List.In b static_guard_bytes ->exists f tail,
Qzf09.routed_leaf b=Some(guarded_leaf f) /\
lookup_code guest_table f ([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with
| |- context[Qzf09.routed_leaf 85]=>exists(strlit "op_sstore")
| |- context[Qzf09.routed_leaf 93]=>exists(strlit "op_tstore")
| |- context[Qzf09.routed_leaf 240]=>exists(strlit "op_create")
| |- context[Qzf09.routed_leaf 245]=>exists(strlit "op_create2")
| |- context[Qzf09.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply nullary_lookup;vm_compute;reflexivity].
Qed.
Theorem static_write_dispatch {F} b(s t:state 64 F)ev msg flag r:
List.In b static_guard_bytes ->has_word s(strlit "op")(n2w b) ->code s=guest_table ->
static_message s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\state_frame t=state_frame s.
Proof.
intros Byte Op Code Static Run Good;destruct(static_guard_routes b Byte)as(fn & tail & L & Fn).
unfold Qzf09.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s Op)as(_ & Path & _);rewrite Path in Run.
unfold guarded_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as <- <-;contradiction].
- destruct(static_prefix_exit en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as <- <-;destruct(static_prefix_exit en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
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
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import asm.
Import panLang.
Import Qz8c Qz51 Qz1bc Qz2ca Qz1b4 Qz1af Qz2e4 Qz4a Qz50 Qz464 Qzc Qz10 Qz2e5 Qz1b0 Qz1b9.
Import lemmas.
Import Qz150 Qz185 Qz42 Qz64 Qz40 Qz11.
Import Qze70 Qz1595.
Local Opaque guest_table evaluate dispatcher.

Lemma rejecting_plain_call f args tail params b sh:
FLOOKUP guest_table f=Some(params,(b,sh)) ->rejects_empty_stack b ->
rejects_empty_stack(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.

Lemma rejecting_local k sh e tail:rejects_empty_stack tail ->rejects_empty_stack(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I || reflexivity].
lazymatch goal with |-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;
destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.

Definition static_reader(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma guard_call_frame {F}(s t:state 64 F)r:code s=guest_table ->evaluate(static_check,s)=(r,t) ->
state_frame t=state_frame s /\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@read_only_observation F _ (fun x:state 64 F=>x)static_reader _ static_check ltac:(vm_compute;reflexivity) s t r C Run).
Unshelve.
intros f H;unfold static_reader in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP guest_table(strlit "require_not_static")=Some([],(function_body guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exact(@read_only_observation F _ (fun x:state 64 F=>x)(fun _=>false)
ltac:(intros f H;discriminate H) (function_body guestFn_require_not_static) eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.

Lemma rejecting_static_prefix tail:rejects_empty_stack tail ->rejects_empty_stack(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(guard_call_frame s u r C Guard)as(Same & Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _ (Bad _ eq_refl))].
- assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(state_frame u)(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.

Fixpoint rejection_check (fuel:nat)(p:prog 64):bool:=
if starts_stack_pop p then true else match fuel with O=>false|S d=>
match p with
| Dec _ _ _ tail=>rejection_check d tail
| Seq(Call(Some(None,None)) f args)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with []=>true|_=>false end) then rejection_check d tail
else match FLOOKUP guest_table f with Some(_,(b,_))=>rejection_check d b|None=>false end
| _=>false end end.

Local Opaque starts_stack_pop rejects_empty_stack.
Lemma rejection_check_sound fuel p:rejection_check fuel p=true ->rejects_empty_stack p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if starts_stack_pop p then true else false)=true ->rejects_empty_stack p).
destruct(starts_stack_pop p)eqn:First;[intros _;exact(starts_pop_rejects p First)|discriminate].
- cbn[rejection_check];destruct(starts_stack_pop p)eqn:First;[intros _;exact(starts_pop_rejects p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply rejecting_local;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
+ apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply rejecting_static_prefix;now apply IH|discriminate Args].
+ destruct(FLOOKUP guest_table _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(rejecting_plain_call _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.

Definition rejecting_opcode (op:word 64):=match dispatch_route op dispatcher with
|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma rejecting_dispatch {F}(s t:state 64 F)op r:
rejecting_opcode op=true ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Check Arg C Zero Run;unfold rejecting_opcode in Check;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Eq & _);rewrite Eq in Run.
pose proof(rejection_check_sound 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qz15a0.

Module Qz15a1.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz60c Qz4f5 Qzc08 Qzf26 Qzf31.
Import Qz1305 Qz1304 Qz1300.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:
mapped start ->frame_record ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof.
intros M Fr.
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
Lemma checked_indexed_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>indexed_stack_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(indexed_stack_phrase_flow q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (indexed_stack_writer M Fr) M fuel site f args Write Here).
Qed.
End Regions.
End Qz15a1.

Module Qz15a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz60c Qz4f5 Qzc08 Qzf26 Qzf31.
Import Qz1305 Qz1304 Qz1300.
Import Qz701 Qz185 Qz3b9 Qz6ff Qze6f Qz15a1.
Import Qz491 Qz48e Qzf6c Qz1303 Qz1a8 Qz12fe.
Lemma operand_indexed_invocation {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site (strlit "stack_pop") args eq_refl Here s p ls rt r z (reached_root _ _) Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock s)) z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Ix).
set(cont:=set_var (strlit "masked") v(set_locals(locals s)z)).
assert(At:binding_reaches s cont (strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(operand_binding_lookup_handles s cont (strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code (code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L0)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v (proj1 M) Ev ltac:(lia) Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qz15a2.

Module Qz15a3.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz60c Qzc08 Qzf26 Qzf31.
Import Qz1305 Qz1304 Qz1300.
Import Qz701 Qz185 Qz3b9 Qz6ff Qze6f Qz15a1.
Import Qz15a2.
Import Qz4f5 Qzf04.
Fixpoint leading_pops (p:prog 64):N :=
match p with DecCall _ _ f _ q=>match operand_binding_price f with Some cost=>cost+leading_pops q|None=>0 end
|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0
|Dec _ _ _ q=>leading_pops q
| _=>0 end.
Lemma placed_height_bounds {F}(s:state 64 F)ev:placed_stack s ev ->stack_in_bounds s ev.
Proof. intros(base & h & cap & fp & top & _ & H & C & Le & Sz & _);unfold stack_in_bounds,cell_nat;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P (s:state 64 F):=indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma short_pop_prefix p:forall (s t:state 64 F)r,mapped s ->frame_record ev ->P s ->cell_nat s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->finish_or_error r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(cell_nat st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr (indexed_stack_transfer st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out) end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) a R st u o (proj1 M) A)as Same;
pose proof(mapped_preserved _ _ _ _ A M)as Mu;
pose proof(indexed_stack_same_data st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A) Live)as Lu;
assert(H:cell_nat u ev 16=cell_nat st ev 16)by(unfold cell_nat,gas_cell;now rewrite (f_equal fst Same:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia) E Flow)] end. }
cbn[leading_pops]in Short;destruct(operand_binding_price m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:Qz81.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:finish_or_error o ->P u).
{ exact(operand_indexed_invocation site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr (conj eq_refl eq_refl) body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:binding_reaches st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(operand_binding_height st cont m m0 l ev cost Price M Fr (proj1(proj1 Live)) (placed_height_bounds st ev (proj2(proj2(proj2(proj1 Live))))) At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(indexed_stack_transfer u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Kept Logic.I))).
pose proof(IHp cont last o (mapped_preserved _ _ _ _ Body M) Fr Next ltac:(lia) Tail Flow)as Last.
match goal with |- P ?dst=>exact(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Kept Flow))end.
Qed.
End Prefix.
End Qz15a3.

Module Qz15a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qz1305 Qz1303.
Lemma indexed_pc_store {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width ((V & C & B & Stack) & G) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
Qed.
End Qz15a4.

Module Qz15a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Definition jump_body (conditional:bool):prog 64:=function_body(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr (RField 0 (Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) && bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=member_name(map strlit ["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(excluded_entry jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:invariant_check (fun q=>jump_dest_write q ||checked_effects(effect_function stack_effect 2)q)(writes_or_reads(effect_function stack_effect 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(gas_addr(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with |-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with |-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W & D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _ |- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import Qz1305 Qz15a4 Qz15a1.
Theorem jump_body_indexed {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(checked_indexed_regions _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(indexed_pc_store x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz15a5.

Module Qz15a6.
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
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qzd71 Qzefe Qzc0c Qzd5e.
Import Qz129a Qz1287.
Import Qze97 Qz12fe Qz12bc Qz12cd Qz6f5.
Import Qz1301 Qze26.
Import Qz1302 Qzf21 Qze99 Qzdde.
Lemma lookup_handles_below_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
heap_ptr_at s hp ->heap_ptr_at t hp ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P ((Rt & Cache & Idx) & Handles) Keys D B Keep.
pose proof Rt as(h & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in H;rewrite Pin in H;injection H as <-.
split;[split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Qz15a6.

Module Qz15a7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.


Import Qzf26 Qzf21 Qze99 Qzf1e Qze97 Qzef6 Qzf0c.
Import Qzf34.
Example calldata_end_checked:checked_effects(effect_function stack_effect 2)calldata_push_end=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1305 Qz15a6 Qz12fe.
Theorem calldata_suffix_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & _ ) & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(lookup_handles_below_heap s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold heap_ptr_at;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(indexed_stack_phrase_flow calldata_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(indexed_stack_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qz15a7.

Module Qz15a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.


Import Qzf26 Qzf21 Qze99 Qzf1e Qze97 Qzef6 Qzf0c.
Import Qzf34.
Import Qz1c Qzf35 Qzf32 Qzf36 Qz4bb Qz60c Qz1d2.
Local Definition chosen_calldata (p:prog 64):bool:=if classical_dec(p=calldata_suffix) then true else false.
Local Definition data_leaf p:=chosen_calldata p ||checked_effects(effect_function stack_effect 2)p.
Local Definition data_call:=writes_or_reads(effect_function stack_effect 2).
Lemma calldata_load_checked:invariant_check data_leaf data_call (function_body guestFn_op_calldataload)=true.
Proof.
cbn[function_body guestFn_op_calldataload body];apply checked_binding_node;[vm_compute;reflexivity|apply checked_sequence_node].
- apply checked_leaf_node;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply checked_declaration_node,checked_binding_node;[vm_compute;reflexivity|].
change(invariant_check data_leaf data_call calldata_suffix=true);apply checked_leaf_node;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.
Import Qz1305 Qz15a7 Qz15a1.
Theorem calldata_load_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_calldataload,s)=(r,t) ->launch_flow r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=function_body guestFn_op_calldataload)in *.
refine(checked_indexed_regions prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t (reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(calldata_suffix_indexed x y ev rec (Some o) bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Live E);destruct o;exact Good || contradiction.
Qed.
End Qz15a8.

Module Qz15a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qzf33 Qzf37 Qzf38 Qzf39 Qzf2e.
Import Qzf3a Qz15a5 Qz15a8 Qz1592 Qz130d Qz130c Qz1305.
Theorem indexed_load_jump_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
load_jump_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(indexed_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(indexed_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold load_or_jump in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(nullary_indexed_dispatch en z (n2w 53)(strlit "op_calldataload")(function_body guestFn_op_calldataload) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(calldata_load_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 86)(strlit "op_jump")(jump_body false) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_indexed false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 87)(strlit "op_jumpi")(jump_body true) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_indexed true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qz15a9.

Module Qz15aa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qzf33 Qzf37 Qzf38 Qzf39 Qzf2e.
Import Qzf3a Qz15a5 Qz15a8 Qz1592 Qz130d Qz130c Qz1305.
Import Qz15a9 Qz158a Qz1590.
Import Qz15a3 Qz3b9.
Definition operand_handler (p:prog 64):option (mlstring*list(exp 64)):=
match p with Seq(panLang.Call(Some(None,None)) f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args) else None|_=>None end.
Lemma operand_handler_sound p f args:operand_handler p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[operand_handler];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with |-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate] end|match goal with |-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition forwarded_count (p:prog 64):N:=
match operand_handler p with Some(f,_)=>match FLOOKUP guest_table f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma forwarded_short {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
cell_nat en ev 16<forwarded_count p ->mapped en ->frame_record ev ->indexed_stack_state en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold forwarded_count in Short;destruct(operand_handler p)as[[f args]|]eqn:Shape;[apply operand_handler_sound in Shape;subst p|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(short_pop_prefix ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count (p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>forwarded_count p end.
Lemma forwarded_handler_short {F}p:forall(en z:state 64 F) ev rec r bs pl rows n bo arr tx log builder msg fence first,
cell_nat en ev 16<nested_operand_count p ->mapped en ->frame_record ev ->indexed_stack_state en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;
try solve[eapply forwarded_short;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Tail Good)as Out.
eapply(indexed_stack_transfer u);[reflexivity|exact Out].
Qed.
Definition opcode_pop_prefix (op:word 64):N:=
match dispatch_route op dispatcher with Some(_,Some leaf)=>
match operand_handler leaf with Some(f,_)=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem short_pop_frame {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
cell_nat s ev 16<opcode_pop_prefix op ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold opcode_pop_prefix in Short.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(operand_handler leaf)as[[f args]|]eqn:Name;[apply operand_handler_sound in Name;subst leaf|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(indexed_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=dispatch_entry s op)in *.
destruct(dispatch_route_sound _ _ _ Route en eq_refl)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases (cell_nat s ev 16)(leading_pops p))as[Direct|Rest].
- exact(short_pop_prefix ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr (indexed_stack_transfer s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Direct Body).
- assert(Forward:cell_nat s ev 16<nested_operand_count p)by lia;exact(forwarded_handler_short p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr (indexed_stack_transfer s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Good)].
Qed.
End Qz15aa.

Module Qz15ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15a3 Qz15aa Qze93 Qz701 Qz185 Qz3b9 Qz18 Qz1e Qz54 Qz4f5 Qz55 Qz81 Qze1 Qz3 Qz5 Qze3 Qz4a Qzde Qz473 Qz2c Qzec Qz1a9 Qz173 Qze6b Qze6f Qz6ff Qz31e Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,P s ->Qz81.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Local Lemma Same(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F)E)). Qed.
Lemma operand_prefix_preserves p:forall (s t:state 64 F)r,mapped s ->frame_record ev ->P s ->cell_nat s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->finish_or_error r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(cell_nat st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr (Same st en eq_refl Live) Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(Same last dst eq_refl Out) end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) a R st u o (proj1 M) A)as Eq;
pose proof(mapped_preserved _ _ _ _ A M)as Mu;
pose proof(Data st u Eq Live)as Lu;
assert(H:cell_nat u ev 16=cell_nat st ev 16)by(unfold cell_nat,gas_cell;now rewrite (f_equal fst Eq:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia) E Flow)] end. }
cbn[leading_pops]in Short;destruct(operand_binding_price m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:Qz81.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:finish_or_error o ->P u).
{ exact(Calls site st m0 l cost Price M Fr (conj eq_refl eq_refl) body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:binding_reaches st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(operand_binding_height st cont m m0 l ev cost Price M Fr (proj1(Stack st Live)) (placed_height_bounds st ev (proj2(proj2(proj2(Stack st Live))))) At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl (Kept Logic.I))).
pose proof(IHp cont last o (mapped_preserved _ _ _ _ Body M) Fr Next ltac:(lia) Tail Flow)as Last.
match goal with |- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl (Kept Flow))end.
Qed.
Lemma forwarded_operand_call (en z:state 64 F)p r:
cell_nat en ev 16<forwarded_count p ->mapped en ->frame_record ev ->P en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold forwarded_count in Short;destruct(operand_handler p)as[[f args]|]eqn:Shape;[apply operand_handler_sound in Shape;subst p|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->P u)by(exact(operand_prefix_preserves p entry u _ M Fr (Same en entry eq_refl Live) Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma forwarded_operand_prefix p:forall(en z:state 64 F) r,
cell_nat en ev 16<nested_operand_count p ->mapped en ->frame_record ev ->P en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;
try solve[eapply forwarded_operand_call;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u o Short M Fr (Same en entry eq_refl Live) Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem short_operand_dispatch(s t:state 64 F)op r:
cell_nat s ev 16<opcode_pop_prefix op ->has_word s(strlit "op")op ->mapped s ->frame_record ev ->P s ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold opcode_pop_prefix in Short.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(operand_handler leaf)as[[f args]|]eqn:Name;[apply operand_handler_sound in Name;subst leaf|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code s=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->P u).
{ destruct(N.lt_ge_cases (cell_nat s ev 16)(leading_pops p))as[Direct|Rest].
- exact(operand_prefix_preserves p entry u _ M Fr (Same s entry eq_refl Live) Direct Body).
- assert(Forward:cell_nat s ev 16<nested_operand_count p)by lia;exact(forwarded_operand_prefix p entry u _ Forward M Fr (Same s entry eq_refl Live) Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qz15ab.

Module Qz15ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qz60c Qz4f5 Qzc08 Qzf26 Qzf31.
Import Qz1305 Qz1304 Qz1300.
Import Qz701 Qz185 Qz3b9 Qz6ff Qze6f Qz15a1.
Import Qz491 Qz48e Qzf6c Qz1303 Qz1a8 Qz12fe.
Import Qz15ab Qz1577 Qz157d Qz1580 Qz1576 Qz15aa Qz8b6.
Lemma operand_catalog_invocation {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,swap_catalog_state origin s ev rec ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
swap_catalog_state origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(stack_call_catalog_observation site s origin ev rec M Fr site (strlit "stack_pop") args eq_refl Here s p ls rt r z (reached_root _ _) Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock s)) z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Keys & Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code (code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L0)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v (proj1 M) Ev ltac:(lia) Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.

Definition short_stack_at {F}(s:state 64 F)(op:word 8):=
exists ev,active_child s ev /\cell_nat s ev 16<opcode_pop_prefix(w2w op).
Theorem short_stack_frame_catalog {F}(s t:state 64 F)ev rec(op:word 8):
short_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other & Active & Short) Fetch M Fr Low Gap St.
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(w2w op))in *.
refine(short_operand_dispatch ev rec (fun x=>swap_catalog_state s x ev rec) (fun x H=>proj1 H)
(fun x y=>swap_catalog_data s x y ev rec) _ en z (w2w op) r Short eq_refl M Fr
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Good).
intros site x;exact(operand_catalog_invocation s site x ev rec).
Qed.
End Qz15ac.

Module Qz15ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qzf33 Qzf37 Qzf38 Qzf39 Qzf2e.
Import Qzf3a Qz15a5 Qz15a8 Qz1592 Qz130d Qz130c Qz1305.
Import Qz15a9 Qz158a Qz1590.
Definition extended_indexed_byte b:=((b=?231)||(b=?232))||load_or_jump b.
Theorem extended_indexed_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
extended_indexed_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(indexed_load_jump_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold load_jump_byte_check;now rewrite Old) Fetch M Fr Low Gap Live Call)].
apply(indexed_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(nullary_indexed_dispatch en z (n2w 231)(strlit "op_swapn")(function_body guestFn_op_swapn) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(op_swapn_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 232)(strlit "op_exchange")(function_body guestFn_op_exchange) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(op_exchange_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qz15ad.

Module Qz15ae.
Import Base.
Import words.
Import Qz15aa Qz15ad Qzf2e Qz2c.
Open Scope N_scope.
(* The list only selects which proof to compute. Check all 256 bytes. *)
Definition check_operands:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition empty_operand_alternative (b:N):bool:=
if List.existsb (Nat.eqb (N.to_nat b)) check_operands then
(0 <? opcode_pop_prefix(n2w b)) || extended_indexed_byte b || (b=?71) || (b=?74)
else extended_indexed_byte b || swap_byte_check b.
Example empty_operand_alphabet:forallb(fun i=>empty_operand_alternative(N.of_nat i))opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Theorem empty_residual_byte (b:word 8):opcode_pop_prefix(w2w b)=0 ->extended_indexed_byte(w2n b)=false ->
swap_byte_check(w2n b)=false ->w2n b=71 \/ w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold empty_operand_alternative in All;change(opcode_pop_prefix(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _) in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold opcode_bytes;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qz15ae.

Module Qz15af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qze93 Qz1576 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Definition driver_stack_placed {F}(s:state 64 F):=exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec.
Definition priced_stack_opcode (op:word 8):=opcode_effect_check stack_effect 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=jump_byte conditional) \/exists exchange,w2n op=extended_swap_byte exchange.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Definition early_dispatch_exit {F}(s:state 64 F)(op:word 8):=
(rejecting_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))) \/
(List.In (w2n op) static_guard_bytes /\exists owner msg flag,static_message s owner msg flag).
Import Qz15ac.
Definition priced_stack_at {F}(s:state 64 F)(op:word 8):=priced_stack_opcode op \/early_dispatch_exit s op \/short_stack_at s op.

Import Qz15ae Qz15ad Qz15aa Qzf2e Qzf0a Qzf3a Qz3b9.
Theorem unpriced_operands {F}(s:state 64 F)(op:word 8)ev:
~priced_stack_at s op ->active_child s ev ->
opcode_pop_prefix(w2w op)<=cell_nat s ev 16 /\
(cell_nat s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:opcode_pop_prefix(w2w op)<=cell_nat s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:opcode_pop_prefix(w2w op)=0)by lia.
destruct(extended_indexed_byte(w2n op))eqn:E.
- unfold extended_indexed_byte,load_or_jump in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold priced_stack_opcode.
destruct E as[[A|A]|[[A|A]|A]].
+ right;right;right;right;right;exists false;exact A.
+ right;right;right;right;right;exists true;exact A.
+ right;right;right;left;exact A.
+ right;right;right;right;left;exists false;exact A.
+ right;right;right;right;left;exists true;exact A.
- destruct(swap_byte_check(w2n op))eqn:S.
+ exfalso;apply No;left;unfold swap_byte_check,placed_byte_check in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold priced_stack_opcode;tauto.
+ destruct(empty_residual_byte op P E S)as[A|A];cbn;auto.
Qed.

Lemma early_exit_frame_catalog {F}(s t:state 64 F)ev rec (op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec (w2w op) Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & msg & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner msg flag r Byte eq_refl (proj1 M) Static Run Good)). }
apply(swap_catalog_data s s z ev rec);[exact(f_equal (@memory_globals F) Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.

Theorem priced_dispatch_footprint {F}(a out:state 64 F)ev rec hp(op:word 8):
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->heap_ptr_at a hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,a)=(None,out) ->
startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional & Byte)|(exchange & Byte)]]]]]|[Early|Short]].
- destruct(stack_dispatch_catalog_footprint a out ev rec (w2w op) 3 Static Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- exact(push_frame_catalog_footprint a out ev rec hp (w2n op) Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(swap_byte_catalog a out ev rec (w2n op) Range Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(calldata_frame_catalog a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(jump_frame_catalog conditional a out ev rec Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(extended_swap_frame exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- destruct(early_exit_frame_catalog a out ev rec op Early Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- destruct(short_stack_frame_catalog a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
Qed.

Theorem placed_catalog_driver_return {F}(s t:state 64 F)rv lower (G:state 64 F->Prop):
let L:=fun u=>G u /\driver_stack_placed u in
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(driver_continuing_invariant L G s t rv lower Lf Gf Start (proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(iteration_launch_results driver s x y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(Finish _ _ Site Done End Time (Lf _ _ Frame Before))as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qz15af.

Module Qz15b0.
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
Theorem reserved_tables_across_older_frame {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
}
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
Theorem older_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
apply Write;lia. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Lemma catalog_word_directory_entry {F}(en:state 64 F)hp tab key segments records zones cell:
catalog_directory en hp tab segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
has_word en(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall x,query_words key 20 x ->exists b len,segments b len /\contained_word b len x) ->
catalog_protected_region segments records zones cell 8 ->
framed_directory_entry en(word_points_to cell(memory en cell)).
Proof.
intros Cat Al (Lo & Hi) K Fit Q Cell.
destruct(catalog_directory_resident en hp tab segments records zones Cat)as(H & Name & Base & Ix & Bounds & Resident).
destruct(catalog_protected_word _ _ _ _ _ cell Cell ltac:(unfold contained_word;lia))as(Covered & Away).
exists hp,tab,key,segments,(catalog_regions records zones);split;[exact H|split;[exact Al|split;[exact Hi|split;[exact Lo|split;[exact Name|split;[exact K|split;[exact Ix|split;[exact Bounds|split;[exact Q|split;[exact Fit|]]]]]]]]]].
split;[|split;intros x ->;assumption].
intros x ->;destruct Covered as(p & n & Known & Range);specialize(Bounds p n Known);unfold contained_word in Range;lia.
Qed.
Theorem catalog_vector_input_word {F}(start en b u z:state 64 F)cell
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
catalog_directory u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\forall x,query_words key 20 x ->exists b len,segments b len /\contained_word b len x) ->
catalog_protected_region segments records zones cell 8 ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Operand Region.
set(frame:=word_points_to cell (memory u cell)).
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz10bc.withdrawal_account_changes)by(cbn[Qz10bc.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
pose proof(catalog_word_directory_entry u hp directory key segments records zones cell Dir A Bound K Fit Words Region)as EntryDir.
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At (proj1 Dir) (proj2 Bound) Setup _ Run cell eq_refl).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here).
Qed.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Theorem growing_vector_input_word {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
runtime_tables_owning u bs tx msg fence first owns ->runtime_catalog_apart_from_packet u bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Build At Run Tables Cat Index.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tx & Fence & Msg & Top & _).
destruct Cat as(h & seg & rec & zones & old & fresh & ix & Ptr & Dir & Block & Rows & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Regions as(_ & _ & Protected & _).
refine(catalog_vector_input_word start en b u z cell hp dir seg rec zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al ltac:(lia) _ Protected).
intros key K;destruct(Index key K)as(r & h & (Fit & Words) & R & Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell u tx 16=Word(table_address q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(reusable_address_unique u h hp r q R (proj1(proj1 Group q Iq)));congruence).
subst q;rename Iq into In.
split;[exact Fit|intros a W;destruct(Words a W)as(p & l & Piece & C)].
destruct(proj1(Sep r In p l Piece))as(q & cap & Known & Lower & Upper);exists q,cap;split;[exact Known|unfold contained_word in *;lia].
Qed.
End Qz15b2.

Module Qz15b3.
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
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz1103 Qz693 Qz1102 Qz6a5 Qz1045.
Import Qz1120 Qz111f Qz114e Qz114d Qz116d Qz1180 Qz1104 Qz1147 Qzc08.
Definition protect_early_region (segments:word 64->N->Prop)(b:word 64)(n:N) (q:word 64)(len:N):=segments q len \/(q=b /\len=n).

Lemma index_with_early_region {F}(s:state 64 F)hp tab size stride segments (records:word 64->Prop) b len:
w2n b+len<=w2n tab ->builder_index s hp tab size stride segments(fun _ p=>records p) ->
builder_index s hp tab size stride (protect_early_region segments b len)(fun _ p=>records p).
Proof.
intros Low Old.
assert(Sep:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments (protect_early_region segments b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout Apart q n [Q|(-> & ->)];[exact(Apart q n Q)|].
destruct Layout as((T & NN & O) & K & KN & _);unfold table_outside_segment;repeat split;left;lia. }
destruct Old as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
exact(conj Ak(conj An(conj Ao(conj End(Sep _ _ _ _ _ Layout Apart))))).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Rest).
split;[exists ks,ns,ord,half,pos,next;exact(conj(Sep _ _ _ _ _ (proj1(proj1 Ready)) Apart)(conj Ready Rest))|].
destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros q n x Q Cell;apply(Same q n x (or_introl Q) Cell).
Qed.

Theorem protect_catalog_prefix {F}(s:state 64 F)hp directory segments records zones floor b len:
catalog_directory s hp directory segments records zones ->catalog_address_floor directory records zones floor ->
88<=w2n b ->24<=len ->w2n b+len<=floor ->floor<=w2n hp ->
let more:=protect_early_region segments b len in
catalog_directory s hp directory more records zones /\catalog_protected_region more records zones b len.
Proof.
intros(H & Name & Base & Bounds & Index & Lists)(Tab & Rs & Zs) Lo Wide End Fit more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+ intros q n [Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+ split;[exact(index_with_early_region s hp directory 20 24 segments records b len ltac:(lia) Index)|].
refine(catalog_frame s s hp hp segments more records zones Lists (N.le_refl _) _ (fun q n Q=>or_introl Q) _).
* intros q n Q;exact(proj2(proj2(Bounds q n Q))).
* intros q n x Q Cell;reflexivity.
- split;[exists b,len;split;[right;auto|lia]|split].
+ intros ad R;right;specialize(Rs ad R);lia.
+ intros ad k q n R Z;right;specialize(Zs ad k q n R Z);lia.
Qed.
End Qz15b3.

Module Qz15b4.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qzcc1 Qzcb8.
Import Qz31b Qzcc2 Qzcc3 Qz54 Qz56 Qz2e9 Qz679 Qz8f.
Local Definition history_invocation_mark(p:prog 64):=match p with
|panLang.Call _ f (Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "history_storage_address")
|_=>false end.
Local Definition history_invocation_path:=[seq_second;declaration_tail;seq_second;seq_first].
Local Example history_invocation_parent:unique_route history_invocation_path history_invocation_mark beacon_call_site history_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem direct_history_call_origin {F}(start s:state 64 F):
mapped start ->reached Qz1e.entry_call start history_call s ->
exists b ret,reached Qz1e.entry_call start beacon_call_site b /\evaluate(beacon_call,b)=(None,ret) /\
reached beacon_call_site b history_call s /\state_frame s=state_frame ret /\clock s<=clock ret /\
FLOOKUP(locals b)(strlit "pl")=FLOOKUP(locals s)(strlit "pl").
Proof.
intros M At.
destruct(recover_route _ _ _ _ _ _ history_invocation_parent (proj1 M) At)as(b & B & Path).
pose proof(route_reaches _ _ _ _ _ Path)as Whole.
destruct Path as(q & a & [= <-] & E1 & q2 & b0 & [= <-] & E2 & q3 & c & [= <-] & E3 & q4 & t & [= <-] & E4 & _ & <-).
assert(First:evaluate(beacon_call,b)=(None,a))by(inversion E1;subst;assumption).
assert(Test:evaluate(choose_history_hash,b0)=(None,c))by(inversion E3;subst;assumption).
assert(AtC:reached Qz1e.entry_call start (Seq choose_history_hash history_call_site) b0)by(eapply reached_child;[eapply reached_child;[exact B|exact E1]|exact E2]).
assert(Last:t=c).
{ change(child_run(Seq history_call after_history)c history_call t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_ & Eq)|(Bad & _)];[exact Eq|discriminate Bad]. }
subst t.
assert(U:unique_route[seq_second;declaration_tail;seq_second](path_mark[seq_first]history_invocation_mark)beacon_call_site history_call_site)by(vm_compute;repeat split;reflexivity).
assert(Pre:follows_route[seq_second;declaration_tail;seq_second]beacon_call_site b history_call_site c)by(exists after_beacon,a;split;[reflexivity|split;[exact E1|]];exists (Seq choose_history_hash history_call_site),b0;split;[reflexivity|split;[exact E2|]];exists history_call_site,c;split;[reflexivity|split;[exact E3|split;reflexivity]]).
pose proof(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1(path_mapped _ _ _ _ M B)) Pre)as Pl.
pose proof(read_only_observation (fun x:state 64 F=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ (proj2(proj2 history_prefix_shape)) b0 _ _ (proj1(path_mapped _ _ _ _ M AtC)) Test)as Same.
exists b,a;split;[exact B|split;[exact First|split;[exact Whole|split]]].
- inversion E2;subst;exact Same.
- pose proof(child_clock_bound _ _ _ _ E2);pose proof(evaluate_clock _ _ _ _ Test);split;[lia|now symmetry].
Qed.
End Qz15b4.

Module Qz15b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import Qz15b3 Qz116d Qz1390 Qz114d Qz111f Qz1104 Qz1147 Qz378 Qz670 Qz114e Qz1180.
Lemma retain_catalog_region parts records zones prefix len b bytes:
catalog_protected_region parts records zones b bytes ->
catalog_protected_region (protect_early_region parts prefix len) records zones b bytes.
Proof.
intros((q & n & Known & Lo & Hi) & Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart].
Qed.
Lemma catalog_directory_at_earlier_word {F}(s:state 64 F)hp tab parts records zones floor cell:
catalog_directory s hp tab parts records zones ->catalog_address_floor tab records zones floor ->
104<=w2n cell ->w2n cell+8<=floor ->floor<=w2n hp ->
let more:=protect_early_region parts (n2w 88) (w2n cell+8-88) in
catalog_directory s hp tab more records zones /\catalog_protected_region more records zones cell 8.
Proof.
intros Dir Floor Low High Limit.
pose (prefix:=n2w 88:word 64);pose (len:=w2n cell+8-88).
assert(P:w2n prefix=88)by reflexivity.
destruct(protect_catalog_prefix s hp tab parts records zones floor prefix len Dir Floor ltac:(lia) ltac:(unfold len;lia) ltac:(unfold len;lia) Limit)as(D & Cover).
set(more:=protect_early_region parts prefix len)in *.
assert(Cell:catalog_protected_region more records zones cell 8).
{ split;[exists prefix,len;split;[right;auto|unfold len;lia]|].
destruct Floor as(_ & R & Z);split.
- intros ad I;right;specialize(R ad I);lia.
- intros ad k p cap I Zone;right;specialize(Z ad k p cap I Zone);lia. }
exact(conj D Cell).
Qed.
Theorem prior_catalog_at_earlier_word {F}(s:state 64 F)bo arr pl rows n bs pivot cell:
prior_withdrawal_catalog s bo arr pl rows n bs pivot ->
104<=w2n cell ->w2n cell+8<=w2n arr+128 ->
prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros(Pay & Journal & Index & hp & tab & parts & records & zones & buf & floor & Dir & Views & Floor & Bound & Key & End & Block & _ & Buf & Sk) Low High.
pose (prefix:=n2w 88:word 64);pose (len:=w2n cell+8-88).
set(more:=protect_early_region parts prefix len).
destruct(catalog_directory_at_earlier_word s hp tab parts records zones floor cell Dir Floor Low ltac:(lia) (proj2 Bound))as(D & Cell).
assert(V: block_catalog_views s hp bs more records zones).
{ destruct Views as(B & Ix);split.
- intros items Slots Ready r Member q bytes Seg;apply retain_catalog_region;exact(B items Slots Ready r Member q bytes Seg).
- intros r Name Ready q bytes Seg;apply retain_catalog_region;exact(Ix r Name Ready q bytes Seg). }
split;[exact Pay|split;[exact Journal|split;[exact Index|]]].
exists hp,tab,more,records,zones,buf,floor;split;[exact D|split;[exact V|split;[exact Floor|split;[exact Bound|split;[exact Key|split;[exact End|]]]]]].
exact(conj(retain_catalog_region _ _ _ prefix len _ _ Block)(conj Cell(conj(retain_catalog_region _ _ _ prefix len _ _ Buf)(retain_catalog_region _ _ _ prefix len _ _ Sk)))).
Qed.

Import Qz15b4 Qz1c3 Qzcc3.
End Qz15b5.

Module Qz15b6.
Import Base Classical.
Import words.
Import panSem.
Import Qz15b5 Qz15b3 Qz116d Qz118d Qz118c Qz118b Qz1394 Qz1396 Qz114e.
Open Scope N_scope.
Lemma earlier_scan_regions parts records zones bs tx buf pivot cell:
let p:=n2w 88:word 64 in let n:=w2n cell+8-88 in let more:=protect_early_region parts p n in
withdrawal_scan_regions parts records zones bs tx buf pivot ->catalog_protected_region more records zones cell 8 ->
withdrawal_scan_regions more records zones bs tx buf cell.
Proof.
intros p n more (B & T & _ & Buf & Key) Cell;unfold withdrawal_scan_regions.
exact(conj(retain_catalog_region _ _ _ p n _ _ B)(conj(retain_catalog_region _ _ _ p n _ _ T)(conj Cell(conj(retain_catalog_region _ _ _ p n _ _ Buf)(retain_catalog_region _ _ _ p n _ _ Key))))).
Qed.
Theorem packet_catalog_at_earlier_word {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:
runtime_catalog_apart_from_packet s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->
104<=w2n cell ->w2n cell+8<=floor ->
runtime_catalog_apart_from_packet s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads & IX) Low End.
pose(p:=n2w 88:word 64);pose(n:=w2n cell+8-88);pose(more:=protect_early_region parts p n).
destruct(catalog_directory_at_earlier_word s hp dir parts records zones floor cell Dir Floor Low End Bound)as(D & Cell).
exists hp,more,records,zones,old,fresh,ix.
do 18 (split;[shelve|]). Unshelve. all:try assumption.
- intros r Member q k Seg;apply retain_catalog_region;exact(Sep r Member q k Seg).
- intros q k Seg;apply retain_catalog_region;exact(SI q k Seg).
- exact(earlier_scan_regions _ _ _ _ _ _ pivot cell Regions Cell).
- intros q k Piece;apply Reads;eapply directory_read_piece_origin;[exact Dir|intros;reflexivity|exact Piece].
Qed.
End Qz15b6.

Module Qz15b7.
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
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz54 Qz10e4.
Import Qz1186 Qz1189 Qz1094.
Import Qz143a Qze97 Qz1178.
Theorem account_scan_reusable_key {F}(initial x u:state 64 F) f body addr bs pl rows n bo arr tx log builder msg fence first:
code initial=guest_table ->reached Qz1e.entry_call initial account_scan_body x ->
List.In(f,body)account_vector_targets ->reached account_scan_body x body u ->has_word u(strlit "addr")addr ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
exists hp r,heap_ptr_at x hp /\reusable_instance_ready x hp r /\gas_cell x tx 16=Word(table_address r) /\
table_bytes r=20 /\owned_query 20 (instance_segments r)addr.
Proof.
intros C Start Target At K Captured G.
destruct(account_scan_vector_item_origin initial x u f body addr C Start Target At K)
as(item & finish & aw & i & value & Aw & T & I & Call & Frame).
destruct G as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & Group & _).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member x tx _ _ spec Rows Member)as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(gas_cell x tx 16=Word(table_address r))in Field;change(table_bytes r=20)in Width.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r In))as Ready.
exists hp,r;split;[exact H|split;[exact Ready|split;[exact Field|split;[exact Width|]]]].
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(state_frame item)=memaddrs(state_frame x));now rewrite Frame).
pose proof(reusable_group_member_source_view x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(state_frame item)a=memory(state_frame x)a);now rewrite Frame))as Classified.
assert(Name:aw=table_address r)by(pose proof(Captured aw Aw);congruence).
destruct(classified_item_return item finish (table_address r) i _ _ ltac:(now rewrite <-Name) I Classified Call)as[Bad|(key & val & E & Fit & Q)];[discriminate Bad|].
injection E as -> ->;rewrite Width in Fit,Q;exact(conj Fit Q).
Qed.
End Qz15b7.

Module Qz15b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz15b2 Qz15b6 Qz15b7 Qz1189 Qz1094.
Definition scan_table_descriptor_words {F}(x u:state 64 F)tx:=
gas_cell u tx 16=gas_cell x tx 16 /\forall aw,gas_cell x tx 16=Word aw ->
forall off,List.In off [0;8;32;40;48;80] ->gas_cell u aw off=gas_cell x aw off.
Lemma scan_table_descriptor_retains_row {F}(x u:state 64 F)bs tx msg fence first owns:
runtime_tables_owning u bs tx msg fence first owns ->scan_table_descriptor_words x u tx ->
forall h r,heap_ptr_at x h ->reusable_instance_ready x h r ->gas_cell x tx 16=Word(table_address r) ->table_bytes r=20 ->
exists top,reusable_instance_ready u top r /\gas_cell u tx 16=Word(table_address r).
Proof.
intros(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & Group & _) (Slot & Fields) h r H R Aw Width.
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell u tx 16=Word(table_address q))in Field.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group q Iq))as Q.
assert(Address:table_address q=table_address r)by congruence.
assert(D:read_table_instance u(table_address r)=read_table_instance x(table_address r)).
{ unfold read_table_instance,read_table_word;repeat rewrite(Fields _ Aw) by (cbn;tauto);reflexivity. }
assert(q=r)by(rewrite <-(read_reusable_instance u top q Q),Address,D;exact(read_reusable_instance x h r R));subst q.
exists top;split;[exact Q|congruence].
Qed.
End Qz15b8.

Module Qz15b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Lemma catalog_region_field parts records zones base len cell:
catalog_protected_region parts records zones base len ->contained_word base len cell ->
catalog_protected_region parts records zones cell 8.
Proof.
intros((q & cap & Known & Lower & Upper) & Recs & Lists)(L & H).
split;[exists q,cap;split;[exact Known|split;lia]|split].
- intros ad I;destruct(Recs ad I);unfold segment_apart in *;lia.
- intros ad k p n I Z;destruct(Lists ad k p n I Z);unfold segment_apart in *;lia.
Qed.
Definition account_header_field {F}(s:state 64 F)tx (cell:word 64):=
cell=(tx+n2w 16)%w \/exists aw off,gas_cell s tx 16=Word aw /\List.In off [0;8;32;40;48;80] /\cell=(aw+n2w off)%w.
Lemma packet_catalog_for_account_header {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:
runtime_catalog_apart_from_packet s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->
account_header_field s tx cell ->
runtime_catalog_apart_from_packet s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads & IX) Field.
destruct Regions as(Bs & Tx & Pivot & Buf & Key).
assert(Slot:forall b len off,catalog_protected_region parts records zones b len ->off+8<=len ->
catalog_protected_region parts records zones (b+n2w off)%w 8).
{ intros b len off Protected Fit;apply(catalog_region_field _ _ _ b len _ Protected).
destruct Protected as((q & cap & Known & L & E) & _).
pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known)as(Q & Size & Top).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Region:catalog_protected_region parts records zones cell 8).
{ destruct Field as[->|(aw & off & Row & Off & ->)];[apply(Slot _ _ _ Tx);lia|].
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(gas_cell s tx 16=Word(table_address q))in Field;rewrite Row in Field;injection Field as ->.
assert(In:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
apply(Slot _ 88 _ (Sep q In _ _ (or_introl(conj eq_refl eq_refl))));cbn in Off;lia. }
exists hp,parts,records,zones,old,fresh,ix;do 18(split;[shelve|]). Unshelve. all:try assumption.
exact(conj Bs(conj Tx(conj Region(conj Buf Key)))).
Qed.
End Qz15b9.

Module Qz15ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Theorem vector_directory_and_protected_words {F}(start en b u z:state 64 F)hp dir parts records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->catalog_directory u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists base len,parts base len /\contained_word base len a) ->
exists top more rs zs,w2n hp<=w2n top<=w2n heap_limit /\directory_growth hp parts records zones more rs zs /\
catalog_directory z top dir more rs zs /\
forall base len a,catalog_protected_region parts records zones base len ->contained_word base len a ->memory z a=memory u a.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
assert(Body:List.In cmd vector_bodies).
{ change(List.In cmd(map snd account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
destruct(catalog_vector_function start en u z cmd hp dir parts records zones rv Body M Base Root (reached_trans _ _ _ _ _ _ Build At)
Dir Al (proj2 Bound) ltac:(intros key K;destruct(Operand key K);auto) Run)as(top & more & rs & zs & Grow & Step & End).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|]]].
intros p len a Region Within;exact(catalog_vector_input_word start en b u z a hp dir parts records zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al Bound Operand (catalog_region_field parts records zones p len a Region Within)).
Qed.
End Qz15ba.

Module Qz15bb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz114b Qz114a Qz1103 Qz116d Qz114e Qz670 Qz1147 Qz1166 Qz111f Qz159 Qz378 Qz184 Qz18 Qz1e Qz628 Qz81 Qze1 Qz5 Qz1 Qz1136 Qz1104 Qz15ba Qz662 Qz15b8.
Open Scope N_scope.

Theorem register_reserved_packet {F}(s t:state 64 F)hp top tab parts records zones packet bytes:
catalog_directory s hp tab parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
heap_ptr_at t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,directory_read_piece s hp tab parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
let more:=with_builder_region parts hp top in
catalog_directory t top tab more records zones /\catalog_protected_region more records zones packet bytes.
Proof.
intros D M Dom End Ptr Grow Low High Name Frame more.
split;[apply(catalog_directory_piece_frame s t hp top tab parts more records zones D M Dom End Ptr ltac:(lia) (or_intror(conj eq_refl Grow)) Name Frame)|].
split;[exists hp,(w2n top-w2n hp);split;[right;auto|lia]|].
destruct D as(_ & _ & _ & Bounds & _ & Cat);destruct Cat as[_ Rows _ _ _ Lim].
split.
- intros ad I;destruct(Rows ad I)as(q & cap & Known & Lower & Upper);specialize(Bounds q cap Known);left;lia.
- intros ad k q cap I R;specialize(Lim ad k q cap I R);left;lia.
Qed.

Lemma registered_packet_after_growth {F}(s t:state 64 F)hp top tab parts records zones more rs zs packet bytes:
catalog_directory s hp tab parts records zones ->catalog_protected_region parts records zones packet bytes ->
directory_growth hp parts records zones more rs zs ->catalog_directory t top tab more rs zs ->
catalog_protected_region more rs zs packet bytes /\
forall b len,directory_read_piece t top tab more rs zs b len ->segment_apart b len packet bytes.
Proof.
intros D P Step Final.
destruct(proj1 P)as(q & cap & Q & L & U);destruct D as(_ & _ & _ & B & _);specialize(B q cap Q).
pose proof(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ P ltac:(lia) Step)as Next.
split;[exact Next|];destruct Next as(Cover & Rows & Zones);destruct Final as(_ & _ & _ & _ & _ & Cat).
exact(catalog_pieces_apart t top tab more rs zs packet bytes Cat Cover Rows Zones).
Qed.
End Qz15bb.

Module Qz15bc.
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
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Definition packet_catalog_with {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes (extra:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones -> Prop):Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
heap_ptr_at s hp /\catalog_directory s hp directory segments records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)) ->instance_ready s hp r) /\
(forall r,List.In r(old++fresh) ->catalog_separates_table segments records zones r) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\w2n arr+128<=w2n(table_address index) /\instance_ready s hp index /\
apart_from(builder_protected_segments bs tx(old++fresh))index /\apart_from(fun b len=>b=buf /\len=64)index /\
catalog_separates_table segments records zones index /\catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\extra hp segments records zones /\
(forall b len,instance_segments index b len ->segment_apart b len packet bytes).

Theorem transport_growing_packet_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes (extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones -> Prop):
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall hp parts records zones old fresh,catalog_directory s hp dir parts records zones ->
withdrawal_scan_regions parts records zones bs tx buf cell ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ directory_growth hp parts records zones more rs zs /\
catalog_directory t top dir more rs zs /\
(forall base len a,catalog_protected_region parts records zones base len ->contained_word base len a ->memory t a=memory s a) /\
ending top more rs zs) ->
packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX) Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
assert(Move:forall r,instance_ready s hp r ->catalog_separates_table parts records zones r ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a (S b len Seg) Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply runtime_group_data_frame;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a (Sep r I b len Seg)).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
Definition runtime_registered_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:=
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun _ parts records zones=>catalog_protected_region parts records zones packet bytes).
Lemma registered_runtime_catalog_apart {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes:
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX).
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[|exact IX];destruct Packet as(Cover & Rows & Zones);destruct Dir as(_ & _ & _ & _ & _ & Cat).
exact(catalog_pieces_apart s hp dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.
End Qz15bc.

Module Qz15bd.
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
Import Qz1395 Qz114d Qz118c.
Import Qz15bc.
Definition rows_avoid_buffer {F}(s:state 64 F)bs tx msg owns dst size:=
forall hp os fs warm,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((os++fs)++warm) ->
forall r,List.In r((os++fs)++warm) ->forall b len,instance_segments r b len ->segment_apart dst size b len.

Definition return_buffer_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size:=
packet_catalog_with s bs pl rows n bo arr tx log buf ws dir floor packet bytes
(fun h parts records zones=>catalog_protected_region parts records zones packet bytes /\
(forall b len,directory_read_piece s h dir parts records zones b len ->segment_apart b len dst size) /\
(forall index,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(Qzc08.table_address index)) ->
instance_ready s h index ->(forall b len,instance_segments index b len ->segment_apart b len packet bytes) ->
forall b len,instance_segments index b len ->segment_apart b len dst size)).
Theorem area_edits_keep_buffer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra:
mapped s ->packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
rows_avoid_buffer s bs tx msg owns dst size ->w2n msg+176<=w2n dst ->
(forall h parts records zones index,catalog_directory s h dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s h index ->
extra h parts records zones ->
(forall b len,instance_segments index b len ->segment_apart b len packet bytes) ->
catalog_protected_region parts records zones packet bytes /\(forall b len,directory_read_piece s h dir parts records zones b len ->segment_apart b len dst size) /\
(forall b len,instance_segments index b len ->segment_apart b len dst size)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+size<=w2n a) ->memory t a=memory s a) ->
return_buffer_catalog t bs pl rows n bo arr tx log buf cell dir floor packet bytes dst size.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Layout & IndexAway)
Ptr Stop Grow Tables Own Packet Arrange Accounts K Dom Byte Write.
destruct(Arrange h parts records zones index Dir Name Ready Layout IndexAway)as(Registered & DirAway & IndexDst).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(heap_ptr_at s hh)in Hh;unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->reusable_instance_ready s hp r /\apart_from owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))|apply(proj1(Full r(in_or_app _ _ _ (or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))|apply(proj1(Full r(in_or_app _ _ _ (or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(Own hp old fresh ws Ptr B T Warm Gr r(in_or_app _ _ _ (or_introl I))b len Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(IndexDst b len Seg)as Far;destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[|exact IndexAway];split;[exact Registered|split].
++ intros b len Piece;apply DirAway;exact(directory_read_piece_origin s t hp top dir parts parts records zones Dir Parts b len Piece).
++ intros r Named Post _ b len Seg;rewrite K,Name in Named;unfold ValWord in Named.
assert(Eq:r=index)by(apply(reusable_address_unique t top top r index (fresh_instance_is_reusable _ _ _ Post)(fresh_instance_is_reusable _ _ _ Ix));congruence).
subst r;exact(IndexDst b len Seg).
Qed.
Theorem area_edits_keep_registration {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra:
mapped s ->packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
rows_avoid_buffer s bs tx msg owns dst size ->w2n msg+176<=w2n dst ->
(forall h parts records zones index,catalog_directory s h dir parts records zones ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s h index ->
extra h parts records zones ->
(forall b len,instance_segments index b len ->segment_apart b len packet bytes) ->
catalog_protected_region parts records zones packet bytes /\(forall b len,directory_read_piece s h dir parts records zones b len ->segment_apart b len dst size) /\
(forall b len,instance_segments index b len ->segment_apart b len dst size)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+size<=w2n a) ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Stop Grow Tables Rows Msg Arrange Accounts K Dom Byte Outside.
destruct(area_edits_keep_buffer s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra
M Catalog H Stop Grow Tables Rows Msg Arrange Accounts K Dom Byte Outside)
as(h & parts & records & zones & old & fresh & index & End & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact(conj Registered IX).
Qed.
End Qz15bd.

Module Qz15be.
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
Import Qz1395 Qz114d Qz118c.
Import Qz15bc.
Import Qz15bd.
Theorem packet_edits_keep_registration {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Top Grow Tables Own Room Accounts Index Dom Byte Write.
refine(area_edits_keep_registration s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes packet bytes
(fun _ parts records zones=>catalog_protected_region parts records zones packet bytes)
M Catalog H Top Grow Tables _ Room _ Accounts Index Dom Byte Write).
- intros h os fs warm Hp B T W Gr r I b len Seg;exact(proj2(proj1 Gr r I)packet bytes b len Own Seg).
- intros h parts records zones idx D Name Ready Registered Away;split;[exact Registered|split;[|exact Away]].
destruct Registered as(Cover & Rows & Zones);destruct D as(_ & _ & _ & _ & _ & Cat).
exact(catalog_pieces_apart s h dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.



Import Qz1399 Qz381 Qzdf6 Qz139a Qz670 Qzd66 Qzd65 Qz118e Qz8b7 Qz139d ProtectedGlobal Qz17c Qz2b5 Qz159 Qz4f Qz1 Qz4a Qz18 Qz1e Qz5 Qz3 Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1395 Qzf0d Qz1394 Qz139e.
Theorem wrapper_results_keep_registered_packet {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_registered_packet s bs pl rows n bo arr tx log buf cell directory floor packet bytes ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_registered_packet t bs pl rows n bo arr tx log buf cell directory floor packet bytes /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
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
+ refine(packet_edits_keep_registration s t bs pl rows n bo arr tx log buf cell directory floor hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qz15be.

Module Qz15bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzddd Qz15b0 Qz15be Qzf0d Qz15bc Qz1394 Qz107e Qz18 Qz5 Qz3 Qze63 Qz139d Qz139b Qzd78 Qzde Qz4a Qz2c2 Qz670.
Open Scope N_scope.

Definition registered_heap {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes :=
runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet bytes.

Theorem registered_table_heap_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->w2n msg+176<=w2n packet ->table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Group & Catalog) Owned Room [H Top Al Size BG TG Dom Byte Older] Accounts Index.
split.
- exact(reserved_tables_across_older_frame s t bs tx msg fence first hp top owns Group H Top Al Size BG TG Dom Byte Older).
- exact(packet_edits_keep_registration s t bs pl rows n bo arr tx log buf ws dir floor hp top msg fence first owns packet bytes
M Catalog H Top (proj1 Size) Group Owned Room Accounts Index Dom Byte (fun a bound _=>Older a bound)).
Qed.

Theorem registered_quiet_start {F}(s t:state 64 F)child rec rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Empty Ev Cur Record Floor Gap Quiet Init Owned Room Run.
pose proof(proj1 Init)as(hp & old & fresh & warm & H & A & High & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(quiet_start_heap_frame s t child rec rv hp startup_catalog_keys handler_catalog_keys ltac:(cbn;tauto)
M Empty Ev Cur Record Floor Gap Quiet H A High Run)as(Frame & Keys).
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Init Owned Room Frame _ _);
apply Keys;cbn;tauto.
- intros b len a Region [_ Bound];pose proof(proj2(proj2(Fits b len Region)));apply(table_older_words _ _ _ _ Frame);lia.
Qed.
End Qz15bf.

Module Qz15c0.
Import Qzddd.
Import Qz159.
Import Qzdbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdbd Qz8b2 Qzd76 Qz3b6 Qz3b8 Qz4a6 Qzd4.
Import Qzd64 Qzddb Qzde9 Qz2b5 Qz2ac.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz6f5 Qze14 Qze11 Qze15 Qzd65 Qzd7b.
Import Qzd7f Qzbfc.
Import Qz1c6 Qz159 Qz321 Qz328 Qz2e9 Qzddd Qz1082 Qz13b2 Qze0 Qz10ff Qz1c7.
Import Qz10d0 Qz88a.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=builder_read_layout s bs bo out tab /\packet_apart_at s bs bo out tab.
End Qz15c0.

Module Qz15c1.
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
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15bc Qz1103.
Theorem runtime_catalog_register_allocation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top packet bytes:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor (w2n hp) ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Stop Grow Inside Fit Dom Byte Global Name Keep.
pose proof(bounded_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor(w2n hp) packet bytes Catalog Inside)as Pre.
unfold runtime_registered_packet.
eapply(transport_growing_packet_catalog s t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>forall b len,directory_read_piece s h dir parts records zones b len ->segment_apart b len packet bytes));[exact Pre|exact Dom|exact Byte|exact Global|].
intros h parts records zones old fresh Dir Regions Rows Group Sep Away.
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(register_reserved_packet s t hp top dir parts records zones packet bytes Dir M Dom Byte Stop Grow Inside Fit Name
ltac:(intros b len P a [L U];apply Keep;pose proof(directory_piece_bounds s hp dir parts records zones Dir b len P);lia))as(Post & Region).
exists top,(with_builder_region parts hp top),records,zones;split;[lia|split].
- unfold directory_growth;split;[intros;now left|split;[intros;now left|intros b len Witness;now left]].
- split;[exact Post|split;[|exact Region]].
intros b len a ((q & cap & Known & Lower & Upper) & _) [L U];apply Keep;pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia.
Qed.
End Qz15c1.

Module Qz15c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qzd65 Qz118e Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Lemma wrapper_prefix_registered {F}(s en:state 64 F)packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) ->
runtime_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).
Proof.
intros M Tables Catalog Layout Span96 Keys.
destruct Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
split;[apply seed_owned_runtime_tables;exact Reservation|].
eapply(runtime_catalog_register_allocation s en bs pl rows n bo arr tx log buf cell dir floor packet stop packet (w2n stop-w2n packet) M _ Heap Top ltac:(lia) (N.le_refl _) ltac:(lia) Dom Byte
(Keys _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) (Keys _ (or_intror(or_intror(or_introl eq_refl)))) Keep).
Unshelve.
pose proof(seed_runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) Catalog)
as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold heap_ptr_at in H,Heap;rewrite Heap in H;injection H as <-.
exists packet,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(catalog_reads_before_frontier s packet dir parts records zones(w2n packet) Dir(N.le_refl _)).
Qed.
End Qz15c2.

Module Qz15c3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qzd65 Qz118e Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Import Qze99 Qz1144 Qz15be Qze97 Qzc08 Qz15c2 Qz107e.
Lemma registered_message_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
state_frame t=state_frame s ->
runtime_tables_owning s bs tx msg fence first owns /\runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz15c3.

Module Qz15c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition registered_frame_step(s t:state 64 F):=reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Lemma root_finish_registered(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->registered_frame_step s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition finish_frame_sites(s:state 64 F)lower:=
(forall ep,evaluate(Qz46d.epilogue_call,s)=(None,ep) ->
eval s(gas_load(strlit "ev")160)<>Some(ValWord(n2w 0)) ->
~(exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->
lower<=clock ep ->registered_frame_step s ep) /\
(forall en res z,reached frame_finish_select s Qz325.finish_body en ->finish_or_error res ->
evaluate(Qz325.finish_body,en)=(res,z) ->lower<=clock z ->registered_frame_step en z) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->registered_frame_step h last).
Theorem registered_finish_select(s t:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->has_word s(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,s)=(None,t) ->lower<=clock t ->finish_frame_sites s lower ->registered_frame_step s t.
Proof.
intros M Owned Room Done Exec Cut (Rollback & Finish & Catch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,registered_frame_step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached frame_finish_select s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Choice).
assert(E:G ep).
{ destruct(classic(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep (clean_epilogue_state s ep C Clean Epi) L).
- destruct(classic(exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w & Snap & Count)|Changes].
+ exact(Transfer s ep (matched_epilogue_state s ep w C Snap Count Epi) L).
+ apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached frame_finish_select s choose_child ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold choose_child in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run kind_test root_finish child_arm ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(root_finish_registered ep t (path_mapped _ _ _ _ M Path) Owned Room Choice) E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(step_decl_path _ _ _ _ _ _ _ _ Arm Choice)as(v & u & [= <-] & Invoke & Body & ->).
destruct(normal_finish_invocation _ _ _ _ (path_code _ _ C _ _ Invoke) Invoke Body)as(en & Here & Entry & [(rv & z & Ret & Exit)|(exn & z & Throw & h & last & Caught & H & Err & Hand & End)]).
+ apply(Transfer z (leave_local ep u(strlit "err2")) Exit).
exact(Pass en z(Finish en (Some(panSem.Return rv)) z Here Logic.I Ret (Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+ apply(Transfer last (leave_local ep u(strlit "err2")) End).
apply(Pass h last(Catch h last exn Caught Err Hand (Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en (Some(Exception(strlit "EvmErr")exn)) z Here eq_refl Throw (Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Qz15c4.

Module Qz15c5.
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
Import Qzed2 Qz6a5 Qze96.
Theorem runtime_group_snapshot {F}(s:state 64 F)bs tx msg fence first hp owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
exists old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\forall (t:state 64 F) stop,heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists old,fresh,warm;refine(conj Block(conj Tx(conj Warm(conj Gr _)))).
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
End Qz15c5.

Module Qz15c6.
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

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz15bc.
Import Qz1342 Qz1321 Qz15c5 Qz11bf Qz114b Qz114a Qzd5b.
Import Qz1180.
Theorem cold_catalog_grows_located {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
catalog_address_floor dir records zones floor ->forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->w2n arr+128<=w2n(table_address ix) ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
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
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow (or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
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
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj (N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem cold_catalog_grows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm
M Cat L Keep Stop Grow Accounts Key Dom Byte (fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem cold_rollback_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(cold_catalog_grows s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Pieces Ix).
unfold heap_ptr_at;rewrite Keys;exact(proj1 Layout).
Qed.
End Qz15c6.

Module Qz15c7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Definition ordinary_mark_layout (s:state 64 F) :=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
(forall hp,heap_ptr_at s hp -> forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall hp old fresh,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp regular(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item).
Lemma ordinary_record_set (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout s ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ordinary_mark_layout t /\ forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp combined pre item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(Rest:instance_group t stop regular(old'++fresh')).
{ rewrite <-NewList;split;[|exact(proj2 Kept)];intros item' I;destruct(proj1 Kept item' I)as(R & A).
split;[exact R|intros b len c k Own Seg;exact(A b len c k (or_introl Own) Seg)]. }
assert(B1:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old').
{ refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros spec J;apply in_app_or in J as[J|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ J)|reflexivity]. }
assert(T1:List.Forall2(represents_block_row t tx)tx_rows fresh').
{ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros spec J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Final:active_block_transaction_tables t bs pl rows count bo arr tx log builder).
{ exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B1|split;[exact T1|]].
split;[rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique|split;[exact Rest|]].
intros b len O;specialize(Bounds b len O);lia.
}
split;[|intros b len x E C;exact(W b len x (or_intror E) C)].
split;[exact Final|split].
- intros h Ht b len E;unfold heap_ptr_at in Ht,P;rewrite P in Ht;injection Ht as <-.
specialize(Ext hp H b len E);lia.
- intros h os fs Ht B' T' G' r I.
destruct(record_groups_agree t stop h bs tx _ _ old' fresh' os fs regular regular B1 T1 Rest B' T' G')as(<- & <-).
rewrite <-NewList in I;intros b len c k E S;exact(proj2(proj1 Kept r I) b len c k (or_intror E) S).
Qed.

Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Lemma ordinary_catalog_set (s t:state 64 F) (block:bool) row tab key value ret:
ordinary_mark_layout s ->scan s ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ordinary_mark_layout t /\scan t /\forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros L Catalog In Slot M T K V Fit Query Body.
split;[exact(proj1(ordinary_record_set s t block row tab key value ret L In Slot M T K V Fit Query Body))|].
destruct L as(G & Bounds & Apart).
exact(withdrawal_catalog_owned_record_set s t bs pl rows count bo arr tx log buf cell directory floor
block row tab key value ret extra G Catalog CellFit BufFit KeyFit In Slot M T K V Fit
ltac:(intros h os fs Bl Tr Gr a Q;destruct(Query a Q)as(b & len & R & W);
exists b,len;exact(conj(or_intror(or_introl R))W)) Bounds Apart Body).
Qed.

Lemma ordinary_record_mark (s t:state 64 F) addr ret :
mapped s ->ordinary_mark_layout s ->scan s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
ordinary_mark_layout t /\ scan t /\ forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:ordinary_mark_layout ent)by(change(ordinary_mark_layout(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin true account_index_table (table_address item) addr (n2w 1) v
L (withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)
In SlotE Me T K V Fit Query Body)as(Updated & New & Keep).
split;[change(ordinary_mark_layout(state_frame t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Lemma ordinary_transaction_mark (s t:state 64 F) addr :
mapped s ->ordinary_mark_layout s ->scan s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
ordinary_mark_layout t /\ scan t /\ forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:ordinary_mark_layout ent)by(change(ordinary_mark_layout(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin false row (table_address item) addr (n2w 1) v
L (withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)
In SlotE Me T K V Fit Query Body)as(Updated & New & Keep).
split;[change(ordinary_mark_layout(state_frame t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(state_frame t)a=memory(state_frame s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a).

Theorem ordinary_optional_account (s t:state 64 F) addr rv :
mapped s ->ordinary_mark_layout s ->scan s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->ordinary_mark_layout u ->scan u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
ordinary_mark_layout v /\scan v /\owns_words u v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout t /\scan t /\owns_words s t.
Proof.
intros M L C Q Addr Witness Run.
refine(owned_catalog_optional_observer extra (fun u=>ordinary_mark_layout u /\scan u /\owns_words s u)
_ _ _ s t addr rv M (conj L(conj C (fun _ _ _ _ _=>eq_refl))) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W);split.
+ change(ordinary_mark_layout(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
intros b len a E A;change(memory(state_frame v)a=memory s a);rewrite Frame;exact(W b len a E A).
- intros u v key Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_transaction_mark u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v key r Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_record_mark u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v r Here (Lu & Cu & W) Body Time.
destruct(Witness u v r Here Lu Cu Body Time)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
Qed.
End OrdinaryMarks.
End Qz15c7.

Module Qz15c8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Lemma ordinary_mark_layout_extend {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra (regions:word 64->N->Prop) hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
(forall b len,regions b len ->extra b len \/
(88<=w2n b /\24<=len /\w2n hp<=w2n b /\w2n b+len<=w2n next)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions last.
Proof.
intros (G & Bounds & ExtraApart) Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in *.
destruct G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+ intros top H b len E;unfold heap_ptr_at in H;rewrite Stop in H;injection H as <-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+ intros top os fs H B T Gr' item I.
destruct(record_groups_agree last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_ & _ & Above & _)].
* exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
* pose proof(instance_span en hp item d size (proj1(proj1 Gr item I)) Seg).
unfold segment_apart;lia.
Qed.

Lemma ordinary_mark_layout_older {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(ordinary_mark_layout_extend en last bs pl rows n bo arr tx log buf extra extra hp next
L G H T Grow Dom Byte Old (fun _ _ R=>or_introl R)).
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
intros b len a E [L H];destruct(EF b len E)as(A & B).
specialize(Bounds hp (proj1 Dir) b len E);apply Keep;lia.
Qed.

Import Qz17c Qz3 Qz8e8 Qzab6 Qz6ad.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Lemma optional_nibble_stable:keeps_key nibble_key after_mpt_calls optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) _ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib.
Qed.
End Qz15c8.

Module Qz15c9.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Example early_sender_exclusion:forallb(excluded_entry sender_alloc_origin early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_sender {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site sender_alloc_origin early_calls a=true ->sender_alloc_origin p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem sender_allocation_sponge {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
sender_alloc_origin p=true ->reached Qz1e.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_sender first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_sender sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_sender sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qz17c.
Theorem sender_descendant_sponge {F}(start alloc u:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start sender_allocation alloc ->
reached sender_allocation alloc p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B At Path;destruct(sender_allocation_sponge start alloc sender_allocation M B eq_refl At)as(S & P & Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys)as(Cs & Cp).
unfold keccak_scratch_layout;rewrite(proj2(reached_keeps_key _ _ Cs _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_st") after_keccak_init sender_allocation=true) Path)),
(proj2(reached_keeps_key _ _ Cp _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_pad") after_keccak_init sender_allocation=true) Path));auto.
Qed.

Theorem sender_body_sponge {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start sender_body u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Site;destruct(recover_route _ _ _ _ start u recovery_sender_route (proj1 M) Site)as(s & At & p & z & [= <-] & Edge & _ & <-).
exact(sender_descendant_sponge start s z sender_body M B At (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)).
Qed.
End Qz15c9.

Module Qz15ca.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.
Import Qz419 Qz197 Qz38f Qz365 Qzf0 Qz9f Qze3.
Import Qz1016 Qz44f Qz1c7 Qzf7 Qz4a Qza1 Qz9c Qz6.
Definition recover_public_call:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";
Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition derive_address_call:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq address_release(panLang.Return(panLang.Const(n2w 0))).
Definition recovery_tag:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma public_call_keeps_scratch {F} (s t:state 64 F) st pad frontier:
code s=guest_table ->keccak_scratch_layout s st pad frontier ->
evaluate(recover_public_call,s)=(None,t) ->keccak_scratch_layout t st pad frontier.
Proof.
intros C (S & P & Bound) E;destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys) as (Cs & Cp).
unfold keccak_scratch_layout;rewrite(run_keeps_key _ _ Cs (recover_public_call,s) C eq_refl _ _ E),
(run_keeps_key _ _ Cp (recover_public_call,s) C eq_refl _ _ E);auto.
Qed.
Import Qzc20 Qz890.
Theorem recovery_preserves_reached_frame {F} (s t:state 64 F) tx cid hp sender st pad frontier ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender ->
(forall (entry last:state 64 F) value,reached recovery_routine s public_key_routine entry ->code entry=guest_table ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 72))) ->
keccak_scratch_layout entry st pad frontier ->evaluate(public_key_routine,entry)=(Some(panSem.Return value),last) ->
holds frame(memory entry) ->holds frame(memory last)) ->
evaluate(recovery_routine,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(marked_scope_path s t (strlit "pk") 72 tagged_public_key hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & AtTag & Tail & Cu & Mark & Pk & Mu & Gu & Space & Cap & Names & Gt & Mt & _).
destruct(seq_return_after recovery_tag recovery_after_tag u last ret (fun a b v R=>byte_assign_exit recovery_tag eq_refl a b _ R) Tail)
as (v & Tag & Calls).
destruct(byte_write_range (local_arg "pk") _ u v hp (w2n hp) 1 Pk ltac:(lia) Tag) as (Lv & Gv & W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame (memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag) Cu).
assert(Lay:keccak_scratch_layout v st pad frontier).
{ destruct Layout as (St & Pad & Rest);unfold keccak_scratch_layout;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=heap_next hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence recover_public_call (Seq derive_address_call release_return) v last ret eq_refl Calls) as (z & Pub & Suffix).
pose proof(public_call_keeps_scratch v z _ _ _ Cv Lay Pub) as Lz.
pose proof(discard_call_locals _ _ _ _ Pub) as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub) Cv) as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(ordinary_call_exit _ _ _ _ _ Pub Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Rcall:reached recovery_routine s recover_public_call v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached recovery_routine s pc (set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(returned_discard_has_clock _ _ _ _ Pub)]]]. }
assert(Tv:has_word v(strlit "tx")tx) by (unfold has_word;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:has_word v(strlit "chain_id")cid) by (unfold has_word;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:has_word v(strlit "pk")hp) by (unfold has_word;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs) in A.
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Tv,Iv,(increment_eval _ _ _ _ Pv) in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(public_key_routine,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
split;[exact(public_key_restores_heap entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as (Hz & Oz).
destruct(returning_sequence derive_address_call release_return z last ret eq_refl Suffix) as (y & Address & Final).
pose proof(discard_call_locals _ _ _ _ Address) as La.
assert(Oy:holds frame(memory y)).
{ destruct(ordinary_call_exit _ _ _ _ _ Address Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Pz:has_word z(strlit "pk")hp) by (unfold has_word;rewrite Lpub,Lv;exact Pk).
assert(Outz:has_word z(strlit "out20")sender) by (unfold has_word;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Pz,Outz in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(function_body guestFn_sender_address_from_public_key,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
refine(sender_address_preserves_allocated_frame entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia) Run frame Above _ _ Oz).
- unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K [_ Over];specialize(Below k K);lia. }
destruct(returning_sequence address_release _ y last ret eq_refl Final) as (end_ & Release & Ret).
assert(My:has_word y(strlit "mark")hp) by (unfold has_word;rewrite La,Lpub,Lv;exact Mark).
destruct(release_mark_call y end_ hp (eq_trans(evaluate_code_invariant _ _ _ _ Address) Cz) My Release) as (Ptr & Mem).
destruct(encoding_return end_ last (panLang.Const(n2w 0))(n2w 0) ret eq_refl Ret) as (-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qz15ca.

Module Qz15cb.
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
Import Qz5 Qz3 Qz81 Qze1 Qz64e Qz898 Qz419 Qz16f Qz629.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz124c Qz124f Qz38b Qzbb3 Qz63 Qz18 Qz2ac Qz697 Qz416 Qz41a Qz7 Qz414 Qz378 Qzc82 Qz1 Qze3.
Definition recovery_encoder_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en encoding_program u ->
exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp /\w2n a+8<=w2n hp.
Definition recovery_hash_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en hash_body u ->
exists st pad frontier out n,keccak_scratch_layout u st pad frontier /\w2n frontier<=w2n a /\
has_word u(strlit "out")out /\has_word u(strlit "n")n /\w2n a+8<=w2n out /\w2n out+32<=dimword 64.
Definition recovery_curve_regions {F}(en:state 64 F) (a:word64) :=
forall u t rv,reached public_key_routine en curve_recovery u ->evaluate(curve_recovery,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.


Theorem public_recovery_regions_word {F}(en z:state 64 F) a rv:
mapped en ->recovery_encoder_regions en a ->recovery_hash_regions en a ->recovery_curve_regions en a ->
evaluate(public_key_routine,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(public_recovery_word en z a rv (proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold recovery_word_writer in Ok;apply existsb_exists in Ok as(nm & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look (function_body guestFn_tx_encode_generic);destruct(Enc _ At)as(hp & fp & sp & Ar & Ord & Low).
destruct(generic_encoding_frame u t hp fp sp v Mu Ar Ord Body)as(next & _ & _ & _ & Frame);exact(Frame a Low).
- lookup_merge_table_body Look (function_body guestFn_keccak256);destruct(Hash _ At)as(st & pad & frontier & out & n & (St & Pad & Ast & Apad & Bs & Bp) & Low & Out & Len & Disj & Fit).
rewrite <-(n2w_w2n n) in Len.
apply(word_keccak256_preserves_frame u t st pad out (w2n n) v (proj1 Mu) St Pad Out Len (w2n_lt n)
Ast Apad ltac:(pose proof(w2n_lt a);lia) ltac:(pose proof(w2n_lt a);lia) Fit Body (word_points_to a(memory u a))).
+ unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
+ reflexivity.
- lookup_merge_table_body Look (function_body guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qz15cb.

Module Qz15cc.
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
Import Qz5 Qz3 Qz81 Qze1 Qz64e Qz898 Qz419 Qz16f Qz629.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz124c Qz124f Qz38b Qzbb3 Qz63 Qz18 Qz2ac Qz697 Qz416 Qz41a Qz7 Qz414 Qz378 Qzc82 Qz1 Qze3.
Import Qz15ca Qz15cb Qz4f.
Theorem sender_recovery_word {F}(s t:state 64 F) tx cid hp sender st pad frontier (a:word64) rv:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender ->
(forall entry,reached recovery_routine s public_key_routine entry ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
recovery_encoder_regions entry a /\recovery_hash_regions entry a /\recovery_curve_regions entry a) ->
evaluate(recovery_routine,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(recovery_preserves_reached_frame s t tx cid hp sender st pad frontier rv (word_points_to a(memory s a))
(proj1 M) Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc & Hash & Curve).
change(memory last a=memory s a);rewrite(public_recovery_regions_word entry last a v
(path_mapped _ _ _ _ M At) Enc Hash Curve Body);exact Own.
Qed.
End Qz15cc.

Module Qz15cd.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz419 Qzef.
Definition sender_cid_operand:exp 64:=match sender_body with Seq(panLang.Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0)end.
Definition sender_recovery_call:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id")
[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")].
Definition after_sender_recovery:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq sender_recovery_call after_sender_recovery.
Proof. reflexivity. Qed.
Lemma sender_call_parameters (v c:panSem.v 64) (sender:word64) pc ls sh:
lookup_code guest_table(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->
pc=recovery_routine /\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\
FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP guest_table(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(recovery_routine,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(shaped_one v(eq_sym V))as[tx ->];destruct(shaped_one c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qz890.
Theorem returning_sender_call_frames {F}(s t:state 64 F) sender:
code s=guest_table ->has_word s(strlit "sender")sender ->evaluate(sender_recovery_call,s)=(None,t) ->
exists en last rv tx cid,reached sender_recovery_call s recovery_routine en /\
evaluate(recovery_routine,en)=(Some(panSem.Return rv),last) /\
has_word en(strlit "tx")tx /\has_word en(strlit "chain_id")cid /\has_word en(strlit "out20")sender /\
globals en=globals s /\memory en=memory s /\memory t=memory last /\globals t=globals last.
Proof.
intros C Send E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(R:reached sender_recovery_call s pc (set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s sender_cid_operand)as[c|];[|discriminate];injection Args as <-.
rewrite C in Look;destruct(sender_call_parameters v c sender _ _ _ Look)as(-> & tx & cid & Tx & Id & Out).
exists (set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End Qz15cd.

Module Qz15ce.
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
Import Qz3 Qz5 Qz81 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz38b.
Definition generic_encoder_mark(p:prog 64):=match p with DecCall k _ f _ (DecCall l _ g _ _)=>
bool_decide(k=strlit "bound") && bool_decide(f=strlit "tx_encode_bound") && bool_decide(l=strlit "buf") && bool_decide(g=strlit "alloc")|_=>false end.
Import Qz600 Qz5bf Qz3ac Qz333 Qz15cd Qz419 Qz15cb Qz630 ProtectedGlobal Qz1014.
Example generic_encoder_outside_writers:forallb(excluded_entry generic_encoder_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:output_tail_floor_check sender_recovery_call=true.
Proof. vm_compute;reflexivity. Qed.



Import Qz159 Qz4f.

Theorem reached_sender_encoder_regions_at_word {F}(start s t pk:state 64 F)lower hp a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
reached sender_recovery_call s public_key_routine pk ->recovery_encoder_regions pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached Qz1e.entry_call start sender_recovery_call s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(reached_exit_clock _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:guest_arenas u).
{ eapply(paired_source_arena generic_encoder_mark start u encoding_program lower);try eassumption;try reflexivity;
try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor generic_encoder_mark sender_recovery_call s u encoding_program (w2n a+8)
generic_encoder_outside_writers (proj1(path_mapped _ _ _ _ Map Recovery)) sender_call_floor_check Floor Here eq_refl)
as(next & Ptr & Bound).
destruct Arenas as(cap & fp & sp & Pointers & Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as <-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qz15ce.

Module Qz15cf.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz419 Qzef.
Import Qz7 Qze1 Qz327 Qz31f Qz15c9 Qz15cd Qz15cb Qz4a Qze3.
Definition sponge_entry_mark(p:prog 64):=match p with
|Dec k One (Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i")
|_=>false end.
Definition calls_keccak_name(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:origins_checked sponge_entry_mark no_origin calls_keccak_name /\sponge_entry_mark hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma sponge_entry_arguments (vs:list(panSem.v 64)) pc ls sh:
lookup_code guest_table(strlit "keccak256")vs=Some(pc,(ls,sh)) ->
exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= _ <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(shaped_one n(eq_sym N))as[len ->];destruct(shaped_one out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem sender_hash_arguments {F}(s u:state 64 F):
code s=guest_table ->reached sender_recovery_call s hash_body u ->
exists dst n,has_word u(strlit "out")dst /\has_word u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D & P) & Hit).
destruct(reached_incoming sponge_entry_mark no_origin calls_keccak_name D P sender_recovery_call s u hash_body C eq_refl eq_refl At Hit)
as(p & v & Seen & _ & [No|(f & args & ls & rt & Fn & _ & (vs & A & Look & _) & ->)]);[discriminate|].
unfold calls_keccak_name in Fn;apply bool_decide_spec in Fn;subst f;rewrite(path_code _ _ C _ _ Seen)in Look.
destruct(sponge_entry_arguments _ _ _ _ Look)as(n & out & N & O);exists out,n;exact(conj O N).
Qed.
Import Qz5d5.
End Qz15cf.

Module Qz15d0.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma binding_before_observer {F} mark allow k sh f args b target (s dest:state 64 F):
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->
reached(DecCall k sh f args b)s target dest ->
exists pc ls rt v z,Qz81.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let bound:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args b)s b bound /\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach mark allow Closed _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition mark_alloc_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem marked_buffer_before_observer {F} mark target key size tail (s dest:state 64 F) hp:
forallb(excluded_entry mark mark_alloc_calls)(functions guestAst)=true ->
mark(marked_buffer key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->
mark target=true ->size<dimword 64 ->code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached(marked_buffer key size tail)s target dest ->
exists u,reached(marked_buffer key size tail)s tail u /\reached tail u target dest /\
has_word u key hp /\w2n hp+size<=w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)
as(pc & ls & rt & val & z & (args & A & L & _) & Run & Edge & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L)as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed (C:code bound=guest_table) Off2 eq_refl Hit Tail)
as(pc2 & ls2 & rt2 & v & mid & (vs & Args & Look & _) & Body & Edge2 & After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls2(dec_clock bound)) mid (n2w size) v C Arg Body)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qz15d0.

Module Qz15d1.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz419 Qzef.
Import Qz7 Qze1 Qz327 Qz31f Qz15c9 Qz15cd Qz15cb Qze3.
Import Qz173 Qz389 Qz44a Qz318 Qz197 Qz38f Qz4a.
Import Qz15cf Qz15d0.
Definition nonhash_recovery_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(excluded_entry sponge_entry_mark nonhash_recovery_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition signature_parameters:=function_body guestFn_signature_recovery_parameters.
Definition after_signature_parameters:=match public_key_hash_tail with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma signature_output_argument (v c:panSem.v 64)(hp:word64) pc ls rt:
lookup_code guest_table(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->
pc=signature_parameters /\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP guest_table(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(signature_parameters,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem signing_buffer_origin {F}(en u:state 64 F) hp:
code en=guest_table ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached public_key_routine en hash_body u ->
exists entry,reached public_key_routine en signature_parameters entry /\reached signature_parameters entry hash_body u /\
has_word entry(strlit "out_hash")hp /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit.
Proof.
intros C Hp Top At.
destruct(marked_buffer_before_observer sponge_entry_mark hash_body (strlit "h") 32 public_key_hash_tail en u hp
ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s & Seen & Path & H & Fit).
pose proof(path_code _ _ C _ _ Seen)as Cs.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters")
[Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]after_signature_parameters)s q t)in Edge.
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Tick) end.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as <-.
rewrite Cs in Look;destruct(signature_output_argument v c hp _ _ _ Look)as(-> & Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(excluded_reach sponge_entry_mark nonhash_recovery_calls nonhash_recovery_closed _ _ _ _
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))
(eq_refl:excludes_site sponge_entry_mark nonhash_recovery_calls after_signature_parameters=true) Tail)as No;discriminate No.
Qed.
End Qz15d1.

Module Qz15d2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz419 Qzef.
Import Qz7 Qze1 Qz327 Qz31f Qz15c9 Qz15cd Qz15cb.
Import Qz173 Qz389 Qz44a Qz318 Qz197 Qz38f Qz4a.
Import Qz42 Qze3 Qz4f9.
Section Trace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=
if stop p then true else if target p then false else if excludes_site target allow p then true else
match p with
|Seq a b=>trace_local a &&framed key a &&trace_local b
|If _ a b=>trace_local a &&trace_local b
|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k))&&trace_local b
|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition traced_value p s:=exists q u,stop q=true /\reached p s q u /\reached q u dst last /\FLOOKUP(locals u)key=Some value.
Lemma trace_value_lift p s q u:child_run p s q u ->traced_value q u ->traced_value p s.
Proof. intros Edge (b & t & S & At & To & K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma trace_value_sound p s:code s=guest_table ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->traced_value p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn [trace_local]in Check;
lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];
destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex;
[pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & Edge & Tail)];[rewrite Eq in T;congruence|];
apply(trace_value_lift _ _ _ _ Edge);pose proof(child_code _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+ apply IHp1;assumption.
+ apply IHp2;try assumption;erewrite framed_sound;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with |- traced_value (if ?cond then _ else _) _=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+ apply IHp;try assumption;change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
Qed.
End Trace.

Section WordTrace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition traced_local :=traced_value stop key dst last (ValWord w).


Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma trace_local_sound p s:code s=guest_table ->trace_local target stop allow key p=true ->
has_word s key w ->reached p s dst last ->traced_local p s.
Proof. exact(trace_value_sound target stop allow key dst last (ValWord w) Closed Hit p s). Qed.
End WordTrace.
End Qz15d2.

Module Qz15d3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz419 Qzef.
Import Qz7 Qze1 Qz327 Qz31f Qz15c9 Qz15cd Qz15cb Qze3.
Import Qz173 Qz389 Qz44a Qz318 Qz197 Qz38f Qz4a.
Import list.
Lemma evaluated_last_local {F}(s:state 64 F) args k (w:word64) vs:
has_word s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma last_parameter_lookup (ps:list(varname*shape))(us:list(panSem.v 64)) k sh v fm:
List.length ps=List.length us ->
FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t] ps IH];intros [|u us] fm E;try discriminate E.
- change(FLOOKUP(fm |+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us (fm |+ (n,u)));cbn in E;lia.
Qed.
Definition plain_forward (discard:bool) f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma last_local_at_callee {F}(s dest:state 64 F) discard f args key (w:word64) target ps k body rt:
code s=guest_table ->has_word s key w ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->
plain_forward discard f (args++[Var Local key])<>target ->
reached(plain_forward discard f (args++[Var Local key]))s target dest ->
exists en,reached body en target dest /\has_word en k w /\code en=guest_table.
Proof.
intros C K Len Fn Ne Path;destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[contradiction|].
assert(Ent:exists ls rt',Qz81.entry_call s f (args++[Var Local key]) q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls & sh & (vs & Args & Look & _) & ->).
destruct(evaluated_last_local s args key w vs K Args)as(us & -> & N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply last_parameter_lookup;lia|exact C]].
Qed.
End Qz15d3.

Module Qz15d4.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz419 Qzef.
Import Qz7 Qze1 Qz327 Qz31f Qz15c9 Qz15cd Qz15cb Qze3.
Import Qz173 Qz389 Qz44a Qz318 Qz197 Qz38f Qz4a.
Import Qz15cf Qz15d0.
Import Qz15d1 Qz15d2 Qz15d3 Qz42.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition signing_variants:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition signing_name k:=strlit(match k with |Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition signing_body k:=function_body(match k with |Signpre155=>guestFn_signing_hash_pre155 |Sign155=>guestFn_signing_hash_155 |Sign2930=>guestFn_signing_hash_2930 |Sign1559=>guestFn_signing_hash_1559 |Sign4844=>guestFn_signing_hash_4844 |Sign7702=>guestFn_signing_hash_7702 end).
Definition variant_args k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition variant_params k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition signing_call k:=plain_forward true(signing_name k)(variant_args k++[local_arg "out_hash"]).
Definition matches_signing_call (p:prog 64) k:=match p with
|panLang.Call(Some(None,None)) f [Var Local x;Var Local o]=>match k with Sign155=>false|_=>
bool_decide((f,x,o)=(signing_name k,strlit "tx",strlit "out_hash"))end
|panLang.Call(Some(None,None)) f [Var Local x;Var Local c;Var Local o]=>match k with Sign155=>
bool_decide((f,x,c,o)=(signing_name k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end
|_=>false end.
Definition observes_signing_call(p:prog 64):=existsb(matches_signing_call p)signing_variants.
Definition signing_mode_body:=function_body guestFn_tx_signing_hash_mode.
Definition mode_args k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));
match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition mode_parameters:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition hash_args:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition signing_hash_call:=plain_forward true(strlit "keccak256")(hash_args++[local_arg "out"]).
Definition observes_signing_hash(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [RField i(Var Local x);RField j(Var Local y);Var Local o]=>
bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out"))
|_=>false end.
Example signing_argument_routes:
trace_local sponge_entry_mark observes_signing_call nonhash_recovery_calls (strlit "out_hash") signature_parameters=true /\
trace_local sponge_entry_mark observes_signing_hash nonhash_recovery_calls (strlit "out") signing_mode_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma signing_call_selected p:observes_signing_call p=true ->exists k,p=signing_call k.
Proof.
unfold observes_signing_call;intros Found;apply existsb_exists in Found as(k & _ & Found);exists k.
destruct k;unfold matches_signing_call in Found;
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;
apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma signing_hash_selected p:observes_signing_hash p=true ->p=signing_hash_call.
Proof.
unfold observes_signing_hash;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition inner_sponge_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma sponge_same_entry {F}(en u:state 64 F):
code en=guest_table ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(q & t & Edge & Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(excluded_reach sponge_entry_mark inner_sponge_calls ltac:(vm_compute;reflexivity) rest _ hash_body u
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as No;discriminate No.
Qed.
Theorem signing_hash_uses_buffer {F}(en u:state 64 F) hp:code en=guest_table ->has_word en(strlit "out_hash")hp ->
reached signature_parameters en hash_body u ->has_word u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants & Hash).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ C Variants Out At)
as(p & caller & Choice & Site & To & Bound);destruct(signing_call_selected p Choice)as(k & ->).
pose proof(path_code _ _ C _ _ Site)as C1.
destruct(last_local_at_callee caller u true(signing_name k)(variant_args k)(strlit "out_hash")hp hash_body
(variant_params k)(strlit "out")(signing_body k)One C1 Bound ltac:(destruct k;reflexivity)
ltac:(destruct k;vm_compute;reflexivity) ltac:(discriminate) To)as(wrapper & W & H & Cw).
assert(Route:signing_body k=plain_forward false(strlit "tx_signing_hash_mode")(mode_args k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(last_local_at_callee wrapper u false(strlit "tx_signing_hash_mode")(mode_args k)(strlit "out")hp hash_body
mode_parameters(strlit "out")signing_mode_body One Cw H eq_refl ltac:(vm_compute;reflexivity) ltac:(discriminate) W)
as(mode & R & O & Cm).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ Cm Hash O R)as(q & call & Mark & Where & Go & V).
apply signing_hash_selected in Mark;subst q.
destruct(last_local_at_callee call u true(strlit "keccak256")hash_args(strlit "out")hp hash_body
[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(path_code _ _ Cm _ _ Where) V eq_refl
ltac:(vm_compute;reflexivity) ltac:(discriminate) Go)as(entry & E & Dst & Ce).
rewrite(sponge_same_entry entry u Ce E);exact Dst.
Qed.
End Qz15d4.

Module Qz15d5.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzef.
Import Qz15c9 Qz15cc Qz15cb Qz15cd Qz5d5 Qz5f7 Qz4a Qze3 Qz419.
Import Qz15ce Qzfc Qz4a6 Qzfda Qz17c ProtectedGlobal.
Import Qz15d4 Qz15d1 Qz15cf Qze1 Qz600 Qz5bf Qz3ac Qz333 Qz3ad Qz318.
Definition public_buffer_mark(p:prog 64):=match p with DecCall _ _ f [] (DecCall k _ g _ _)=>
bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(excluded_entry public_buffer_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.






Import Qz7 Qz159 Qz4f.

Theorem initialized_signing_buffer_at_word {F}(start s pk:state 64 F)hp a:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n a ->
reached sender_recovery_call s public_key_routine pk ->recovery_hash_regions pk a.
Proof.
intros Map Base Seen Heap (Below & Limit) Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(sender_hash_arguments s u Code Here)as(dst & n & Dst & Len).
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor public_buffer_mark sender_recovery_call s pk public_key_routine (w2n a+8)
public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf & Buf & Gap & Fit).
pose proof(path_code _ _ Code _ _ Public)as Cp.
destruct(signing_buffer_origin pk u buf Cp Buf Fit At)as(entry & From & To & Out & Size).
pose proof(signing_hash_uses_buffer entry u buf (path_code _ _ Cp _ _ From)Out To)as Same.
unfold has_word in Dst,Same;rewrite Dst in Same;injection Same as <-.
assert(Layout:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier).
{ destruct(recover_route _ _ _ _ start s recovery_sender_route (proj1 Map)Seen)
as(alloc & Visit & p & ready & [= <-] & Edge & _ & <-).
eapply(sender_descendant_sponge start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists sponge_state_address,sponge_pad_address,sponge_frontier,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(heap_next dst(n2w 32)));lia.
Qed.
End Qz15d5.

Module Qz15d6.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Theorem reached_allocated_slot {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F) low:
let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in
unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->
branch_slot_route key ds tail=true ->alloc_mark site=true ->
forallb(excluded_entry alloc_mark Qz3ad.writer_family)(functions guestAst)=true ->
output_tail_floor_check root=true ->size<dimword 64 ->code start=guest_table ->
reached Qz1e.entry_call start root initial ->pointer_property(above_floor low)initial ->reached root initial goal last ->
exists b,has_word last key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C Begin At)as(s & Seen & q & u & D & E & Tail).
change(Some tail=Some q)in D;injection D as <-.
pose proof(path_code _ _ C _ _ Begin)as Ci;pose proof(path_code _ _ Ci _ _ Seen)as Cs.
destruct(observed_output_floor alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b & Hp & Low & High).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc & ls & rt & val & t & (vs & Args & Look & _) & Run & En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
rewrite Cs in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t (n2w size) val Cs Arg Run)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold has_word;rewrite(branch_lexical_slot _ _ _ _ _ _ _ (proj2 U) Slot (child_code _ _ _ _ Cs E) Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qz15d6.

Module Qz15d7.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz3a0 Qz946.
Import Qz962 Qz963 Qz91d.
Import Qz964.
Fixpoint lexical_paths (mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then [[]] else []) ++
match p with
|Seq a b=>List.map(cons seq_first)(lexical_paths mark a)++List.map(cons seq_second)(lexical_paths mark b)
|If _ a b=>List.map(cons conditional_yes)(lexical_paths mark a)++List.map(cons conditional_no)(lexical_paths mark b)
|Dec _ _ _ b=>List.map(cons declaration_tail)(lexical_paths mark b)
|DecCall _ _ _ _ b=>List.map(cons binding_tail)(lexical_paths mark b)
|_=>[] end.
Lemma followed_lexical_path {F} ds mark p(s:state 64 F)q t:
mark q=true ->follows_route ds p s q t ->List.In ds(lexical_paths mark p).
Proof.
revert p s;induction ds as[|d ds IH];intros p s Mark Path.
- destruct Path as[-> _];destruct q;cbn [lexical_paths];rewrite Mark;left;reflexivity.
- destruct Path as(b & u & Child & _ & Next);specialize(IH b u Mark Next).
destruct d,p;try discriminate Child;injection Child as <-;cbn [lexical_paths];apply List.in_or_app;right;
first[apply List.in_map;exact IH|apply List.in_or_app;first[left;apply List.in_map;exact IH|right;apply List.in_map;exact IH]].
Qed.
Theorem followed_push_path {F} ds ext (row st:state 64 F):
follows_route ds erase_step row(allocating_push ext)st ->ds=push_route ext.
Proof.
intro Path;pose proof(followed_lexical_path ds (push_mark ext) erase_step row (allocating_push ext) st ltac:(destruct ext;reflexivity) Path) as In.
assert(Only:lexical_paths(push_mark ext)erase_step=[push_route ext]) by(destruct ext;vm_compute;reflexivity).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
End Qz15d7.

Module Qz15d8.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition point_key(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition point_input(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition point_target(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition point_root(k:point_use):=match k with normalize_sum=>function_body guestFn_ec_mul2|_=>curve_recovery end.
Definition point_alloc_tail k:=match find_binding(point_key k)(point_root k) with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition point_use_mark k(p:prog 64):=match p with
|panLang.Call _ f(Var Local x::_ )|DecCall _ _ f(Var Local x::_) _=>bool_decide(f=point_target k /\x=point_key k)|_=>false end.
Definition point_alloc_mark k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=point_key k)|_=>false end.
Definition point_use_route k:=List.hd [](lexical_paths(point_use_mark k)(point_alloc_tail k)).
Definition point_use_site k:=lexical_at(point_use_route k)(point_alloc_tail k).
Example point_use_routes k:
unique_route(binding_tail::point_use_route k)(point_use_mark k)(DecCall(point_key k) One(strlit "alloc")[Const(n2w 96)](point_alloc_tail k))(point_use_site k) /\
route_root_checks(binding_tail::point_use_route k)(point_use_mark k)sender_recovery_call=true /\
branch_slot_route(point_key k)(point_use_route k)(point_alloc_tail k)=true /\
forallb(excluded_entry(point_alloc_mark k)Qz3ad.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_point_pointer {F} k(start s u:state 64 F) low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot sender_recovery_call (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qz15d8.

Module Qz15d9.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15d8.
Import list.
Lemma later_parameters_frame (names:list varname)(args:list(panSem.v 64)) tab k:
forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab |++ ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros [|v vs] tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab |+ (x,v)) |++ ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma forwarded_first_word {F}(s:state 64 F) f arg rest k (b:word64) ps sh body rt pc ls r:
code s=guest_table ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->
FLOOKUP guest_table f=Some((k,sh)::ps,(body,rt)) ->Qz81.entry_call s f(arg::rest)pc ls r ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D (vs & A & L & _);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate].
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L)as(_ & ->);unfold has_word.
change(FLOOKUP((FEMPTY |+ (k,ValWord b)) |++ ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite later_parameters_frame by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition point_body wide:=if wide:bool then function_body guestFn_ec_mul2 else function_body guestFn_ec_to_affine.
Definition point_formal wide:=strlit(if wide:bool then "out" else "pt").
Definition point_name wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition point_header wide(p:prog 64):=if wide:bool then match p with
|Seq(panLang.Call _ f [Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end
else match p with Dec k _(panLang.Load _ (Op asm.Add[Var Local n;Const w]))(DecCall d _ g _ (Seq _ (DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64 /\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition point_decl_mark wide(p:prog 64):=point_header wide p.
Definition calls_point wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=point_name wide)|_=>false end.
Example point_body_origins wide:
forallb(declaration_origin(point_decl_mark wide)(fun f=>bool_decide(f=point_name wide)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(point_decl_mark wide)(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites(calls_point wide)sender_recovery_call=(if wide then [point_use_site multiply_out] else [point_use_site normalize_sum;point_use_site normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]);
(strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma entered_point_pointer {F} k(s:state 64 F)args ls rt b:
code s=guest_table ->has_word s(point_key k)b ->calls_here(point_use_site k)(point_target k)args ->
Qz81.entry_call s(point_target k)args(point_body(match k with multiply_out=>true|_=>false end))ls rt ->
has_word(set_locals ls(dec_clock s))(point_input k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_ <-].
- eapply(forwarded_first_word s (strlit "ec_mul2")(Var Local(strlit "pq")) _ _ _ multiparameters One (function_body guestFn_ec_mul2) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "pq")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "sum")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem point_entry_region {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_body wide)u ->
exists b,has_word u(point_formal wide)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(reached_incoming(point_decl_mark wide)(fun _=>false)(fun f=>bool_decide(f=point_name wide))D Parents sender_recovery_call s u (point_body wide) Cs
ltac:(destruct wide;reflexivity) ltac:(destruct wide;reflexivity) At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:calls_point wide p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[calls_point];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _ (point_use_site ?k) _=>
destruct(reached_point_pointer k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(entered_point_pointer k st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto]end.
Qed.
End Qz15d9.

Module Qz15da.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Definition decompress_call:=match find_binding(strlit "okr")curve_recovery with Some b=>b|None=>Skip end.
Definition decompress_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition pr_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition decompressor_entry(p:prog 64):=match p with Dec k _ (Var Local x) _=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition decompress_name(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:
unique_route[binding_tail]decompress_mark(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]decompress_call)decompress_call /\
forallb(excluded_entry pr_alloc_mark Qz3ad.writer_family)(functions guestAst)=true /\
forallb(declaration_origin decompressor_entry decompress_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent decompressor_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites decompress_mark sender_recovery_call=[decompress_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition decompress_caller(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>decompress_name f|_=>false end.
Example all_decompress_callers:guest_sites decompress_caller sender_recovery_call=[decompress_call].
Proof. vm_compute;reflexivity. Qed.
Lemma decompressor_out {F}(s:state 64 F) args ls rt b:
code s=guest_table ->has_word s(strlit "pr")b ->calls_here decompress_call(strlit "secp256k1_decompress_r")args ->
Qz81.entry_call s(strlit "secp256k1_decompress_r")args(function_body guestFn_secp256k1_decompress_r)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call (vs & Args & Look & _).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_ <-];cbn[OPT_MMAP eval]in Args;unfold has_word in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(function_body guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);reflexivity.
Qed.
Theorem reached_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(function_body guestFn_secp256k1_decompress_r)u ->
exists b,has_word u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(reached_incoming decompressor_entry(fun _=>false)decompress_name Decl Parents sender_recovery_call s u (function_body guestFn_secp256k1_decompress_r) Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:decompress_caller p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(reached_allocated_slot sender_recovery_call [] decompress_mark pr_alloc_mark (strlit "pr") 96 decompress_call decompress_call
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity) eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(decompressor_out st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto].
Qed.
End Qz15da.

Module Qz15db.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qzfda Qz159 ProtectedGlobal Qz876.
Import Qz125e Qz1257 Qz124f Qz15cb Qz15cd Qz124c Qz419 Qz4a Qz629 Qz64e.
Import Qz15da Qz15d9 Qz1017 Qz124e Qz124d Qz600 Qz3ac Qz333 Qz15ce Qz3ad Qz318.
Example multiplication_entry_observed:forallb(excluded_entry(point_decl_mark true)Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz15db.

Module Qz15dc.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c Qz1017.
Inductive emission_link:=sender_key|public_curve|emit_x|emit_y.
Definition link_owner k:=match k with sender_key=>recovery_routine|public_curve=>public_key_routine|_=>curve_recovery end.
Definition link_scope k:=match k with sender_key=>match find_binding(strlit "pk")recovery_routine with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>link_owner k end.
Definition source_slot k:=strlit(match k with sender_key=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition link_func k:=strlit(match k with sender_key=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition link_mark k(p:prog 64):=match k,p with
|sender_key,panLang.Call _ f [Var Local tx;Var Local cid;_]=>bool_decide(f=link_func k /\tx=strlit "tx" /\cid=strlit "chain_id")
|public_curve,DecCall _ _ f [_;_;_;_;Var Local o] _=>bool_decide(f=link_func k /\o=strlit "out64")
|emit_x,panLang.Call _ f [Var Local x;_]|emit_y,panLang.Call _ f [Var Local x;_]=>bool_decide(f=link_func k /\x=strlit(match k with emit_y=>"qy"|_=>"qx" end))
|_,_=>false end.
Definition link_route k:=List.hd [](lexical_paths(link_mark k)(link_scope k)).
Definition link_site k:=lexical_at(link_route k)(link_scope k).
Definition pk_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:
unique_route(binding_tail::link_route sender_key)(link_mark sender_key)
(DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](link_scope sender_key))(link_site sender_key) /\
route_root_checks(binding_tail::link_route sender_key)(link_mark sender_key)sender_recovery_call=true /\
branch_slot_route(strlit "pk")(link_route sender_key)(link_scope sender_key)=true /\
forallb(excluded_entry pk_alloc_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:
unique_route(link_route k)(link_mark k)(link_scope k)(link_site k) /\
route_root_checks(link_route k)(link_mark k)sender_recovery_call=true /\branch_slot_route(source_slot k)(link_route k)(link_scope k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem key_buffer_at_call {F}(start s t:state 64 F)low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(link_site sender_key)t ->exists b,has_word t(strlit "pk")b /\low<=w2n b /\w2n b+72<=w2n heap_limit.
Proof.
intros C R H P;destruct key_buffer_routes as(U & S & K & Cl).
exact(reached_allocated_slot sender_recovery_call _ _ _ (strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity) eq_refl C R H P).
Qed.
Theorem link_preserves_output {F} k(start s t:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->reached sender_recovery_call s(link_site k)t ->
exists en,reached sender_recovery_call s(link_scope k)en /\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U & Safe & Slot).
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C R P)as(en & From & Way);exists en;split;[exact From|].
exact(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ (path_code _ _ C _ _ R) _ _ From) Way).
Qed.
End Qz15dc.

Module Qz15dd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz81 Qz1e Qz3 Qz5 Qz1 Qzc8d Qz15d3.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import list.
Lemma evaluated_last_expression {F}(s:state 64 F) args e (w:word64) vs:
eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma passed_last_expression {F}(s:state 64 F) f args e (b:word64) ps k body rt pc ls sh:
code s=guest_table ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->Qz81.entry_call s f(args++[e])pc ls sh ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D (vs & A & Look & _);destruct(evaluated_last_expression s args e b vs V A)as(us & -> & N).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);apply last_parameter_lookup;lia.
Qed.
End Qz15dd.

Module Qz15de.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Definition link_arguments k:=match link_site k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[] end.
Definition link_args k:=List.removelast(link_arguments k).
Definition link_offset k:=match k with sender_key=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with sender_key|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(link_offset k))]|_=>Var Local(source_slot k)end.
Definition link_word k(b:word64):=match k with sender_key|emit_y=>(b+n2w(link_offset k))%w|_=>b end.
Definition link_result k:=match k with sender_key=>public_key_routine|public_curve=>curve_recovery|_=>be32_emitter end.
Definition link_param k:=strlit(match k with sender_key=>"out64"|_=>"out" end).
Definition prior_params k:=let word4:=Comb[One;One;One;One]in match k with sender_key=>[(strlit "tx",One);(strlit "chain_id",One)]
|public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)]
|_=>[(strlit "a",word4)]end.
Example link_dispatch k:
link_arguments k=link_args k++[link_value k] /\List.length(prior_params k)=List.length(link_args k) /\
FLOOKUP guest_table(link_func k)=Some(prior_params k++[(link_param k,One)],(link_result k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma forwarded_output {F} k(s:state 64 F) args ls rt b:code s=guest_table ->has_word s(source_slot k)b ->
calls_here(link_site k)(link_func k)args ->Qz81.entry_call s(link_func k)args(link_result k)ls rt ->
has_word(set_locals ls(dec_clock s))(link_param k)(link_word k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A & L & Fn).
assert(Args:link_arguments k=args)by(destruct k;exact(proj2 Call)).
rewrite <-Args,A in Ent;refine(passed_last_expression s (link_func k)(link_args k)(link_value k) _ (prior_params k) _ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value link_word link_offset eval OPT_MMAP];unfold has_word in H;rewrite H;reflexivity.
Qed.
End Qz15de.

Module Qz15df.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15de Qz1017.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition first_link stage:=match stage with public_stage=>sender_key|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition stage_root stage:=match stage with emitter_stage=>curve_recovery|_=>sender_recovery_call end.
Definition stage_links stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[first_link stage]end.
Definition stage_entry stage (p:prog 64):=match stage,p with
|public_stage,DecCall _ _ f [] (DecCall k _ g _ (DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters")
|curve_stage,DecCall k _ f _ (Seq _ (DecCall d _ g [_;panLang.RStruct(Const w::_)] _))=>bool_decide(w=n2w 13822214165235122497 /\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt")
|emitter_stage,Seq(If _ (DecCall k _ f [RField i(Var Local x)] _) _) _=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3 /\x=strlit "a")
|_,_=>false end.
Definition stage_callees stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
(match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition invalid_link stage(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=link_func(first_link stage))&&negb(existsb(fun k=>link_mark k p)(stage_links stage))
|_=>false end.
Example stage_origins stage:let entry:=stage_entry stage in let name:=link_func(first_link stage)in
forallb(declaration_origin entry(fun f=>bool_decide(f=name)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry(invalid_link stage)(stage_callees stage))(functions guestAst)=true /\
excludes_site(invalid_link stage)(stage_callees stage)(stage_root stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:guest_sites(link_mark k)Qz1e.entry_call=[link_site k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem reached_link {F} stage(start r u:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(stage_root stage)r ->
reached(stage_root stage)r(link_result(first_link stage))u ->
exists k t args ls rt,List.In k(stage_links stage) /\reached(stage_root stage)r(link_site k)t /\
calls_here(link_site k)(link_func k)args /\Qz81.entry_call t(link_func k)args(link_result k)ls rt /\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D & Parents & Closed & Safe).
destruct(reached_incoming(stage_entry stage)(fun _=>false)(fun f=>bool_decide(f=link_func(first_link stage)))D Parents
(stage_root stage) r u (link_result(first_link stage)) Cr ltac:(destruct stage;reflexivity) ltac:(destruct stage;reflexivity)
R ltac:(destruct stage;reflexivity))as(p & t & At & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(excluded_reach _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>link_mark k p)(stage_links stage)=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[invalid_link]in Good;
assert(E:bool_decide(link_func(first_link stage)=link_func(first_link stage))=true)by(apply bool_decide_spec;reflexivity);
rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k & K & Tag).
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Root At) Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[stage_links first_link]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qz15df.

Module Qz15e0.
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
Import Qz1e Qz81 Qz318 Qz44a Qze1 Qz5 Qz3 Qz4f Qz67 Qz8f Qz1 Qz2ac Qz197 Qz389 Qz173 Qz2ef Qz419 Qz7 Qz4f9 Qz15d0.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ae Qz3b8 Qz1259 Qz600 Qz333 Qz3ac Qz5bf Qz3ad Qz18 Qz1e.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz31e Qz32a Qze3 Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df Qz4a.
Definition buffer_region {F}(s:state 64 F) key low size:=exists b,has_word s key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Lemma recovered_public_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s public_key_routine u ->buffer_region u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(reached_link public_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(key_buffer_at_call start s st low C Root Floor Site)as(b & Hb & Lo & Hi).
pose proof(forwarded_output sender_key st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
Lemma recovered_curve_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery u ->buffer_region u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(reached_link curve_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(link_preserves_output public_curve start s st C Root Site)as(pk & P & Same).
destruct(recovered_public_buffer start s pk low C Root Floor P)as(b & Hb & Lo & Hi).
assert(H:has_word st(source_slot public_curve)b)by(unfold has_word;rewrite Same;exact Hb).
exists b;split;[exact(forwarded_output public_curve st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) H Call Ent)|auto].
Qed.
Theorem emitted_curve_buffer {F}(start s en u:state 64 F)low:code start=guest_table ->
reached Qz1e.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery en ->reached curve_recovery en be32_emitter u ->buffer_region u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(reached_link emitter_stage start en u C Full At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(link_preserves_output k start s st C Root Caller)as(orig & O & Same).
destruct K as[<-|[<-|[]]];destruct(recovered_curve_buffer start s orig low C Root Floor O)as(b & Hb & Lo & Hi).
all:assert(H:has_word st(strlit "out")b)by(unfold has_word;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(forwarded_output emit_x st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(forwarded_output emit_y st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
End Qz15e0.

Module Qz15e1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz3 Qz1 Qz15d9 Qz124f Qz15da Qz624 Qz124e Qz3ac Qz333 Qz15db Qz18 Qz629 Qz124d Qz5bf Qz2ac Qz15cb Qze1 Qz81 Qz125e Qz15e0 Qz419 Qz1017 Qze3 Qz1257 Qz15cd Qz15ce Qz1e Qz600 Qz159 Qz1014 Qz4f.

Open Scope N_scope.

Theorem recovery_curve_at_older_word {F}(start s pk:state 64 F)hp a ws:
mapped start ->reached Qz1e.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
reached sender_recovery_call s public_key_routine pk ->recovery_curve_regions pk a.
Proof.
intros Map Seen Heap (Below & Limit) Workspace Stable Public en t rv At Run.
assert(Call:reached Qz1e.entry_call start sender_recovery_call s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(path_code _ _ (proj1 Map) _ _ Call)as Code.
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s curve_recovery en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(curve_recovery_from_product en t a rv (path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look (function_body guestFn_fn_mul).
exact(reached_scalar_product_word start v z ws a res Map
(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _ (reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt heap_limit)as Fit.
split;[|split;[|split]];intros e E.
+ destruct(reached_decompression_output start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(point_entry_region true start s e (w2n a+8)(proj1 Map)Call Floor Path)
as(dst & Out & Low & High).
destruct(observed_output_floor (point_decl_mark true) sender_recovery_call s e mul2 (w2n a+8)
multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))
as(cap & Ptr & Gap & Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+ destruct(point_entry_region false start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ destruct(emitted_curve_buffer start s en e (w2n a+8)(proj1 Map)Call Floor Curve E)
as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qz15e1.

Module Qz15e2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1 Qz624 Qz44f Qz15d5 Qz41a Qz18 Qz2ac Qz5d5 Qz15cb Qz81 Qz419 Qz15e1 Qze3 Qz15c9 Qz15cd Qz15ce Qz15cc Qz1e Qz159 Qz1014 Qz4f.

Open Scope N_scope.

Theorem returning_initialized_sender_keeps_older_word {F}(start s t:state 64 F)lower hp sender a ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "sender")sender ->heap_ptr_at s hp ->
w2n sender+20<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
heap_ptr_at t hp /\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap (Room & Limit) Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(returning_sender_call_frames s t sender(proj1 Ms)Sender Run)
as(en & last & rv & tx & cid & At & Body & Tx & Id & Out & EnterG & EnterM & ExitM & ExitG).
pose proof(sender_body_sponge start s Map Base Seen)as Layout.
assert(EnLayout:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout in *;rewrite EnterG;exact Layout. }
assert(EnHeap:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n heap_limit)by lia.
assert(Regions:forall pk,reached recovery_routine en public_key_routine pk ->
recovery_encoder_regions pk a /\recovery_hash_regions pk a /\recovery_curve_regions pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+ exact(reached_sender_encoder_regions_at_word start s t pk lower hp a Map Base Releases Saved Seen
Run Time Heap (proj1 Older)Limit Public).
+ split.
* exact(initialized_signing_buffer_at_word start s pk hp a Map Base Seen Heap Older Above Public).
* exact(recovery_curve_at_older_word start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(sender_recovery_word en last tx cid hp sender _ _ _ a rv
(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below
(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast & Cell).
split.
- unfold heap_ptr_at;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Qz15e2.

Module Qz15e3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz17c Qz1 Qz624 Qz32a Qz6ad Qzc85 Qz876 Qz18 Qz2ac Qz8eb Qze1 Qz81 Qz1254 Qze3 Qz5 Qz1e Qz1014.

Open Scope N_scope.

Local Example sender_after_state_init:
forallb(cut_entry tail_marker recovery_prefix_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_sender_workspace_before_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start sender_body s ->
exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs /\
forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed & Scan & Target).
destruct(reached_cut _ _ _ Closed _ _ _ _ Code Scan Target At)as(q & st & Marker & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & Block & Workspace & Floor).
pose proof(path_code _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Ct
(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st p v Ct
eq_refl (reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Qz15e3.

Module Qz15e4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.

Import Qz118e Qz118d Qzc06.
Lemma scan_catalog_above_block_parts {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
catalog_directory en hp directory segments records zones ->
catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones ->
separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_address_floor directory records zones floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
catalog_directory last top directory segments records zones /\
catalog_table_snapshot last top bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones /\
forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor
Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0 & _ & _ & H & _ & _ & BsTx & TxEnd & _).
unfold heap_ptr_at in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a [Lo Hi].
pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece).
pose proof(directory_piece_bounds en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(catalog_directory_piece_frame en last hp top directory segments segments records zones Dir M Dom Byte Top
(proj1 Span)(or_introl eq_refl) (Names _ (or_intror(or_intror(or_introl eq_refl)))) Pieces).
- split.
+ refine(proj1(catalog_snapshot_after_growth en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold contained_word in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
+ split.
* exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp top buf segments records zones
Group (proj1 Dir) Top A Span (Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))
Dom Byte Keep (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ix).
* exact Pieces.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions) Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & _).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj (N.le_trans _ _ _ Bound (proj1 Span)) Regions))))).
Qed.

Lemma bounded_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs<=w2n arr+128 ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs (proj1 Dir) Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(catalog_reads_before_frame en last h top directory seg seg rec zones ceiling index
Dir Reads Pieces Global (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last h top _ _ _ (table_lanes index) _ Content (proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg [Lo End];pose proof(instance_span en h index b len (conj Base(conj Width(conj Wide Content))) Seg).
apply Keep;lia.
Qed.
End Qz15e4.

Module Qz15e5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5 Qz459 Qz454 Qz5f7 Qz63 Qz5d5 Qz1e Qz81 Qz18 Qze1 Qz318 Qz32d Qz330 Qz44d Qz8ad Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table.
Import Qz1014.
Definition sender_alloc_mark(p:prog 64):=match p with
|DecCall k One f [Const w] _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24)
|_=>false end.
Local Example sender_alloc_closed:
forallb(excluded_entry sender_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry sender_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem sender_allocation_heap {F}(start alloc:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start sender_allocation alloc ->
lower<=clock alloc ->heap_ptr_at alloc hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C & I).
assert(A:guest_arenas alloc).
{ refine(paired_source_arena sender_alloc_mark start alloc sender_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.
End Qz15e5.

Module Qz15e6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz2b5 ProtectedGlobal Qz624 Qz450 Qz15e4 Qz107e Qz15e5 Qzddb Qze50 Qz662 Qz3.
Definition sender_regions (extra:word 64->N->Prop) (key:word 64) b len :=
extra b len \/(b=key /\ len=24).
Lemma allocated_sender_query extra key:
aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(sender_regions extra key)key.
Proof.
intros Al Fit;split;[lia|intros a (j & J & ->);exists key,24;split;[right;auto|]].
unfold contained_word;rewrite(query_cell_address key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)sender_recovery_call=true /\
globals_check(builder_index_name false)(preserves_key(builder_index_name false)24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)sender_recovery_call=true /\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start sender_body s ->evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
reached Qz1e.entry_call start sender_allocation alloc ->
heap_ptr_at alloc key ->heap_ptr_at s hp ->has_word s(strlit "sender")key ->
aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n heap_limit ->
memory s=memory alloc ->globals s=globals alloc |+ (strlit "heap_ptr",ValWord hp) ->
forall bs pl rows n bo arr tx log buf extra,w2n sponge_frontier<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc ->
query_owned(sender_regions extra key)key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf (sender_regions extra key) t /\
w2n bs+80<=w2n key /\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\
forall cell directory floor,w2n bs<=floor ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead (Space & Limit) Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group & _).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsTx & TxKey & Bs & Ts & _).
unfold heap_ptr_at in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(initialized_sender_workspace_before_block input ctxt s0 k s D At)as(bs' & ws & Name & Low & Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->heap_ptr_at t hp /\memory t a=memory alloc a).
{ intros a L E;destruct(returning_initialized_sender_keeps_older_word start s t lower hp key a ws
M Base U P At Run Cut Sender Hptr ltac:(lia) ltac:(lia) E ltac:(lia) Stable)as(End & W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qze50.reached_byte_order _ _ _ _ At);symmetry;exact(Qze50.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name [<-|[<-|[<-|[<-|[]]]]];
first [rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_directory_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_directory_globals)s t None(proj1 Ms)Run)];
rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)).
{ refine(active_table_frame alloc t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) key hp Group Hkey End Ahead
ltac:(lia) _ _ Dom Be (fun a L E=>proj2(Keep a L E))).
- exact(Names _ (or_introl eq_refl)).
- exact(Names _ (or_intror(or_introl eq_refl))). }
split;[exact(allocated_sender_query extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(ordinary_mark_layout_extend alloc t bs pl rows n bo arr tx log buf extra (sender_regions extra key) key hp
Layout Active Hkey End ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) _).
intros b len [Old|[-> ->]];[now left|right;change(w2n sponge_frontier)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp
(path_mapped _ _ _ _ M Before) Group Scan Below Hkey End Ahead ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) Names).
Qed.
End Qz15e6.

Module Qz15e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz6f8 Qz8ad Qz173.
Import Qz159 Qz1c3 Qzc5b Qz1c2 Qzc5e Qz2ac Qz3b8 Qz4f9 Qzc5a Qz50 Qz51 Qz1 Qz8c Qz2b5 Qzd4 Qze7 Qz9f.
Import Qzc5f.
Import Qz13a3 Qz38a.
Definition ordinary_after_fresh_mark(p:prog 64):=match p with
|Seq(Assign Global k _)(DecCall _ _ name _ _)=>bool_decide(k=strlit "bal_index") && bool_decide(name=strlit "encode_transaction")
|_=>false end.
Example ordinary_after_fresh_observer:
forallb(excluded_entry ordinary_after_fresh_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry ordinary_after_fresh_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem ordinary_prefix_arenas {F}(start m:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start(transaction_after_fresh false)m ->
lower<=clock m ->guest_arenas m.
Proof.
intros M B U P At Cut;destruct ordinary_after_fresh_observer as(Closed & Init).
refine(paired_source_arena ordinary_after_fresh_mark start m (transaction_after_fresh false) lower Closed Init eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz15e7.

Module Qz15e8.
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
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qze0 Qz2e9 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qzfe8.
Import Qzfea Qz1d0.
Import Qz1058.
Import Qz1059 Qz13a3 Qzfc Qzf7 Qzbb4 Qz327 Qz31f Qzae5 Qz1057 Qz330 Qzef Qzfe5 Qz318.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition encoded_store_mark (high:bool)(q:prog 64):=match high,q with
| false,Store _ (RField 0 (Var Local k))
| true,Store _ (RField 1 (Var Local k))=>bool_decide(k=strlit "enc")
| _,_=>false end.
End Qz15e8.

Module Qz15e9.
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
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qze0 Qz2e9 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qzfe8.
Import Qzfea Qz1d0.
Import Qz1058.
Import Qz1059 Qz13a3 Qzfc Qzf7 Qzbb4 Qz327 Qz31f Qzae5 Qz1057 Qz330 Qzef Qzfe5 Qz318.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz15e8 Qz38a Qzbb3.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma seq_prefix_step a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma binding_prefix_step k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->
mark(DecCall k sh f args b)=false ->
exists pc ls rt v mid,Qz81.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh /\
caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma marked_sequence_stop a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b /\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Qz15e9.

Module Qz15ea.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Qz15ea.

Module Qz15eb.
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
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qz1058 Qzef.
Import Qz1059 Qz105d Qz105a Qz876 Qz32a Qz4a6 Qz2a9 Qz4f9 Qz15ea.
Definition indexed_payload high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:
forallb(excluded_entry transaction_route_mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine transaction_route_mark outside_transaction_entry tx_body=true /\
incoming_slot transaction_route_mark(strlit "index")tx_body=true /\
forall high,incoming_slot(payload_parent(indexed_payload high))(strlit "index")receipt_prefix=true.
Proof. repeat split;try (vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma reached_receipt_index {F} high (s u:state 64 F):
code s=guest_table ->reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=indexed_payload high).
assert(K:payload_mark k(Store(receipt_field_address high)(receipt_field_source high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin & Closed & Check & _).
destruct(receipt_parent _ _ _ _ _ Origin C At K)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way (proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Qz15eb.

Module Qz15ec.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz104d Qzc5b.
Example receipt_allocation_unique_check:
forallb(excluded_entry receipt_alloc_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated receipt_alloc_mark outside_beacon p)) Qz1e.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem unique_receipt_allocation {F}(start s t:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start receipt_alloc s ->reached Qz1e.entry_call start receipt_alloc t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed & Static).
exact(unique_marked_state _ _ Closed Qz1e.entry_call start receipt_alloc s t C Static eq_refl A B).
Qed.
End Qz15ec.

Module Qz15ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4f9.
Import Qz67 Qz159 Qz15eb Qz105d Qz105a Qz1059 Qz4a6 Qz31e Qz15ea Qz2a9 Qz32a Qz876 Qzc5b Qzc5d Qzfe5 Qzfea Qzf7 Qzfe6 Qz4ff Qz150 Qze3.
Import extra.
Import Qz15e8 Qz330 Qz15ec Qzbb4 Qzbb3 Qzbb5 Qz1252.
Definition encoded_parent_route(high:bool):=
[seq_second;seq_second;binding_tail]++(if high then [seq_second] else []).
Definition encoded_parent_node(high:bool):=if high then Seq(descriptor_write true)descriptor_tail else after_transaction_encoding.
Example encoded_parent_checks:forall high,
sole_parent(encoded_store_mark high)(encoded_parent_node high) /\
unique_route(encoded_parent_route high)(path_mark [seq_first](encoded_store_mark high))tx_body(encoded_parent_node high) /\
slot_route(strlit "index")(encoded_parent_route high)tx_body=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.

Theorem descriptor_store_ordinal {F} high(start u pub:state 64 F)count:
mapped start ->reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
reached Qz1e.entry_call start(descriptor_write high)u ->
exists j,has_word u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent & Route & Slot).
assert(On:encoded_store_mark high(descriptor_write high)=true)by(destruct high;reflexivity).
destruct(recover_sole_parent _ _ _ _ _ Parent (proj1 M) At On)as(x & Seen & Edge).
destruct(recover_route _ _ _ _ start x Route (proj1 M) Seen)as(en & Entry & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(reached_transaction_history start en M Entry)as(init & head & j & ls & rv & last & Visit & Past & Guard & Id & Cap & Rest).
destruct(count_publication_origin start init M Visit)as(pub2 & Pub2 & _ & Same).
pose proof(unique_receipt_allocation start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold has_word;rewrite Keep;exact Id|].
apply(active_prefix_ordinal start init head j count M Visit Past);[unfold has_word;rewrite Same;exact Count|exact Guard].
Qed.
End Qz15ed.

Module Qz15ee.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Qzd4 Qz1af Qz69 Qz8c Qz2b6 Qz50 Qz51 Qz1 Qze7 Qzbb4 Qz105a Qz105d Qz41 Qz38e Qz67 Qz4a.
Open Scope N_scope.
Local Opaque evaluate.
Definition output_descriptor_address off high:exp 64:=Op asm.Add
([gas_load(strlit "bo")off;Panop Mul[loc "index";panLang.Const(n2w 16)]]++(if high:bool then [panLang.Const(n2w 8)]else [])).
Definition output_descriptor_store off key high:prog 64:=Store(output_descriptor_address off high)
(RField(if high:bool then 1 else 0)(Var Local key)).





Lemma output_descriptor_address_eval {F}(s:state 64 F) bo arr idx off high:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=panSem.Word arr ->has_word s(strlit "index")idx ->
eval s(output_descriptor_address off high)=Some(ValWord(if high then (slice_address arr idx+n2w 8)%w else slice_address arr idx)).
Proof.
intros B D W I;pose proof(read_stored_scalar s (gas_addr(strlit "bo")off) _ _ (gas_address_eval _ _ _ _ B) D W)as R.
change(eval s(gas_load(strlit "bo")off)=Some(ValWord arr))in R.
unfold output_descriptor_address;remember(gas_load(strlit "bo")off)as e in *.
destruct high;cbn[List.app eval OPT_MMAP loc];rewrite R,I.
- change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(arr+(idx*n2w 16+n2w 0))%w)=Some(ValWord(arr+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Theorem execution_descriptor_stores {F}(s u t:state 64 F) bo arr idx off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=panSem.Word arr ->has_word s(strlit "index")idx ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr idx ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
let dst:=slice_address arr idx in memory t dst=Word ptr /\memory t(dst+n2w 8)%w=Word len /\
forall a,a<>dst ->a<>(dst+n2w 8)%w ->memory t a=memory s a.
Proof.
intros B D W I Pair Sep First Second;cbn zeta.
assert(V:eval s(RField 0(Var Local key))=Some(ValWord ptr))by(cbn[eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (output_descriptor_address_eval s bo arr idx off false B D W I) V First)as(_ & Ptr & Kept).
destruct(store_keeps_bindings _ _ _ _ First)as[L G].
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(now rewrite G).
assert(Du:memaddrs u(bo+n2w off)%w)by(now rewrite(proj1(evaluate_invariants _ _ _ _ First))).
assert(Wu:gas_cell u bo off=Word arr)by(unfold gas_cell;rewrite Kept by exact Sep;exact W).
assert(Iu:has_word u(strlit "index")idx)by(unfold has_word;rewrite L;exact I).
assert(Vu:eval u(RField 1(Var Local key))=Some(ValWord len))by(cbn[eval];rewrite L,Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (output_descriptor_address_eval u bo arr idx off true Bu Du Wu Iu) Vu Second)as(_ & Len & Kept2).
assert(Ne:forall a:word 64,a<>(a+n2w 8)%w).
{ intros a E;apply(f_equal(fun x=>(x-a)%w))in E;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in E;discriminate. }
split;[rewrite Kept2 by apply Ne;exact Ptr|split;[exact Len|intros a X Y;exact(eq_trans(Kept2 a Y)(Kept a X))]].
Qed.
End Qz15ee.

Module Qz15ef.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qz8f3 Qzbfd.
Import Qz23 Qz450 Qzce5 Qzc03 Qzcc0 Qzce8 Qzce9.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzce1 Qzce0.
Import Qzcea Qz4ff Qzc01 Qzceb Qzc05 Qzce5 Qzcec Qzcdf.
Import Qzd16 Qzce4 Qzd18 Qz8bd Qzcd0 Qzcd1 Qzce2.
Import Qzcd7 Qz4a Qzd4 Qz8c Qz670 Qzd49 Qzd48 Qzd4a Qz3ad.
Import Qz109c Qzd50 Qzd4f Qzd1f.
(* The returned request blob occupies fresh memory. In the old heap only
   the output count and the two words of its selected descriptor may change. *)
Theorem request_append_footprint {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
let slot:=(arr+idx*n2w 16)%w in
exists next,globals t=globals s |+(strlit "heap_ptr",ValWord next) /\
w2n hp+8<=w2n next<=w2n heap_limit /\
memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M Hp (oldhp & buf & bs & tab & H & Sk & Lo & Sp & (Bo & BoEnd & (old & Ptr & Fit & Hi) & Flds) & Rows) Ix Run slot.
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
rewrite Hp in Ptr;injection Ptr as <-.
destruct(Flds 56 arr (or_introl eq_refl))as(_ & A).
destruct(Flds 64 idx (or_intror(or_introl eq_refl)))as(_ & K).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(appended_payload_frame s t hp len rv M Hp Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->leaf_table_slot s bo off w ->leaf_table_slot pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }

assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(appended_descriptor_frame pub fin bo arr idx hp len rv Bp (Fields 56 arr ltac:(lia) A)(Fields 64 idx ltac:(lia) K) Blob Nn Ne Publish)as(G & Count & Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.

Import Qzd57 Qzd4b.
Lemma journal_output_append {F}(s t:state 64 F)bo arr idx rv:
mapped s ->journal_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
journal_output_state t bo arr (idx+n2w 1)%w.
Proof.
intros M (hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap &
(B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows) Count Run.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx (or_intror(or_introl eq_refl)))as(_ & I).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(returning_append_owned s t hp bo arr idx bs tab (journal_output_regions key log bo arr)
len rv M H Hi Len B A I ltac:(lia) Fit Count (or_introl(or_intror(or_introl(conj eq_refl eq_refl))))
(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Rows Run)
as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first [split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v [E|[E|[]]];inversion E;subst;split;first [lia|assumption].
Qed.

Import Qz378.
Lemma request_append_separate_words {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
forall b len,w2n b+len<=w2n hp ->segment_apart b len bo 72 ->segment_apart b len arr 128 ->
forall a,contained_word b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(request_append_footprint s t hp bo arr idx rv M H Output Ix Run)as(next & G & Span & Count & Keep).
destruct Output as(h & buf & bs & tab & Old & Sk & Lo & Gap & (B & BoEnd & top & Fields) & Rows).
destruct top as(q & Q & Fit & Hi).
unfold heap_ptr_at in H,Old;rewrite H in Old,Q;injection Q as <-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;
pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold segment_apart in Out,Arr;unfold contained_word in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.

Import Qzc08 Qzc09 Qzd5b.
Lemma request_append_table_group {F}(s t:state 64 F)hp bo arr idx rv owns items:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
instance_group s hp owns items ->owns bo 72 ->owns arr 128 ->
exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\instance_group t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(request_append_footprint s t hp bo arr idx rv M H Out Ix Run)as(next & G & Span & Count & Frame).
exists next;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(group_data_frame s t hp next owns items Group ltac:(lia) D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready & Apart).
destruct(instance_span s hp q b len Ready Seg)as(_ & End).
apply(request_append_separate_words s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold segment_apart in *;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold segment_apart in *;tauto.
Qed.
End Qz15ef.

Module Qz15f0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz10e3 Qz1390 Qz10e0 Qzd5d Qz111f Qzc0c Qz10e4 Qzed2 Qz107e Qzd63 Qz4a Qzc08 Qzc09 Qzd5b Qz10e1 Qzc06 Qz378 Qzd64 Qz54 Qz8de Qz159 Qz6aa Qz6a5 Qz6a4 Qz670 Qz184 Qzd4.
Open Scope N_scope.

Import panLang.
Import Ast.
Import Qz15ef Qzd4f Qzd50 Qzd57 Qzd1f Qz18 Qz1e Qz5 Qz3 Qz4f Qzc01 Qz8c Qzd4 Qz4a.

Local Lemma append_block_slots {F}(s t:state 64 F)bs (hp:word64) items:
w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[account_index_table])in *.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows account_index_table List.app List.In]in H.
repeat destruct H as[<-|H];try (vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs ((Dom & Slot) & Width & Stride) Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold gas_cell in *;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.

Theorem request_append_indexed_views {F}(s t:state 64 F)bs pl rows n bo arr idx rv:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
journal_output_state s bo arr idx ->w2n idx<8 ->
indexed_block_tables s bs pl rows n bo arr ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
indexed_block_tables t bs pl rows n bo arr /\
forall hp top segments records zones,heap_ptr_at s hp ->heap_ptr_at t top ->
block_catalog_views s hp bs segments records zones ->block_catalog_views t top bs segments records zones.
Proof.
intros M Bs J Ix (hp & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch) Run.
pose proof(journal_output_forget _ _ _ _ J)as Out.
destruct(J)as(old & key & l & bs0 & tab & Old & Sk & L & Cap & Low & Before & End & Gap & Fields & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Read as(Bs0 & Tab & Sp & Head & TabEnd & Away & Contents);rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(request_append_separate_words s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(request_append_footprint s t hp bo arr idx rv M H Out Ix Run)as(top & Gl & Grow & Count & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(BoR:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(ArrR:buffer_block_regions bs pl rows n log bo arr buf arr 128)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
destruct(request_append_table_group s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)
as(next & Next & Span & NewGroup).
unfold heap_ptr_at in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as <-.
assert(Header:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72 (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold segment_apart in *;tauto.
- specialize(Away arr 128 (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold segment_apart in *;tauto. }
assert(ReadyTop:instance_ready t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl D B _).
intros b len a Seg Cell.
destruct(instance_span s hp r b len (conj Base(conj W(conj Wide Content))) Seg)as(Begin & Bound).
apply(Keep b len Bound);[unfold segment_apart;right;lia|unfold segment_apart;right;lia|exact Cell].
}
assert(Binding:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items)
by(exact(append_block_slots s t bs hp items ltac:(lia) D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
* exact ReadyTop.
* split;[|exact Scratch].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
-- exact(Apart b len c k (or_introl Prefix) Segment).
-- right;pose proof(instance_span s hp r c k Ready Segment)as(_ & Bound);lia.
-- exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
- intros h z segments records zones Old Top (Peers & IndexView).
unfold heap_ptr_at in Old,Top;rewrite H in Old;injection Old as <-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as <-.
split.
+ intros other B' R' q In.
assert(other=items)by(exact(bound_instance_list_unique t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows (fun item InItem=>proj1(proj1 Group item InItem)) q In).
+ intros q Name Q.
assert(q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Qz15f0.

Module Qz15f1.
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
Import Qz8c Qze6 Qzd57 Qz4a Qzd1f Qzd4 Qzc01 Qzd50 Qz50 Qz9d Qze1 Qz1 Qz450 Qzfed Qz1059 Qz4f Qz670 Qz5 Qz378 Qz9e Qz159.
Open Scope N_scope.

Lemma receipt_counter_write {F}(s t:state 64 F)bo off name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
evaluate(accumulate off name,s)=(r,t) ->
globals t=globals s /\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[gas_load(strlit "bo")off;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _ <-;auto].
destruct(op_returns_word s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _ <-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Qz15f1.

Module Qz15f2.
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
Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Definition returning_account_leaf {F} root (start:state 64 F) body (P Q:state 64 F->Prop):=
forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition funded_heap_assertion {F}(frame:heap_assertion)(s:state 64 F):=
holds frame(memory s) /\exists hp,heap_ptr_at s hp /\owned_below frame hp /\w2n hp<=w2n heap_limit.
Lemma commit_balance_returns_frame {F} root (start mid post:state 64 F) frame rv:
mapped start ->returning_account_leaf root start commit_body (funded_heap_assertion frame) (fun s=>holds frame(memory s)) ->
reached root start commit_balance mid ->funded_heap_assertion frame mid ->
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At) Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
change(holds frame(memory(state_frame u)));rewrite Frame;exact Kept.
Qed.
Theorem credit_preserves_older_frame {F} root (start:state 64 F) frame:
mapped start ->
returning_account_leaf root start lookup_body (fun s=>holds frame(memory s)) (funded_heap_assertion frame) ->
returning_account_leaf root start commit_body (funded_heap_assertion frame) (fun s=>holds frame(memory s)) ->
returning_account_leaf root start credit_body (fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(account_update_before_commit _ start b fin hp rv M Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & _).
assert(Ready:funded_heap_assertion frame mid).
{ split;[exact(frame_below frame hp (memory b)(memory mid) W Owned Live)|].
exists(heap_next hp(n2w 56));split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(commit_balance_returns_frame _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(state_frame t)));rewrite End;change(holds frame(memory(state_frame fin)));rewrite Finish;exact Kept.
Qed.
End Qz15f2.

Module Qz15f3.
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
Import Qz1c6 Qz3 Qzdd1 Qz1 Qz10a4 Qz15f2 Qz4a Qz51 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz74 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).
Definition clear_after_destroy:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition clear_after_lookup:=match clear_after_destroy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition clear_first_store:=match clear_after_lookup with Seq _ q=>q|_=>Skip end.
Definition clear_last_store:=match clear_first_store with Seq _ q=>q|_=>Skip end.

Lemma copied_field_frame {F}(s t:state 64 F)hp off value frame:
mapped s ->has_word s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->
holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
holds frame(memory t) /\globals t=globals s /\has_word t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
split;[|split;[exact G|unfold has_word;rewrite L;exact A]].
apply(holds_local frame (memory s)(memory t));[|exact Live].
intros x Cell;refine(store_above s t _ _ _ (w2n hp) M (increment_eval _ _ _ _ A) _ E x _).
- rewrite frame_slot_offset by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem clear_preserves_older_frame {F} root (start:state 64 F) frame:
mapped start ->
returning_account_leaf root start (function_body guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->
returning_account_leaf root start (function_body guestFn_get_account) (fun s=>holds frame(memory s))(funded_heap_assertion frame) ->
returning_account_leaf root start (function_body guestFn_modify_state_commit)(funded_heap_assertion frame)(fun s=>holds frame(memory s)) ->
returning_account_leaf root start clear_body (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "destroy_storage")args) clear_after_destroy s t rv eq_refl Run)as(u & Invoke & Tail).
destruct(returning_local_call s u None(strlit "destroy_storage")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(state_frame u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start clear_after_destroy u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & _).
assert(Fn2:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ AtU) Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz & hp & H & Owned & Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence account_copy_call clear_first_store b fin rv eq_refl Rest)as(c & Copy & Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b c hp Mb H Hi Copy)as(Ac & Range & (G & W)).
assert(Lc:holds frame(memory c))by(exact(frame_below frame hp (memory b)(memory c) W Owned Lz)).
assert(AtC:reached root start clear_first_store c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 0))(Const(n2w 0))) clear_last_store c fin rv eq_refl Writes)as(d & Zero & More).
pose proof(w2n_lt(heap_next hp(n2w 56)))as Limit.
destruct(copied_field_frame c d hp 0 _ frame (path_mapped _ _ _ _ M AtC) Ac ltac:(lia) Owned Lc Zero)as(Ld & Gd & Ad).
assert(AtD:reached root start clear_last_store d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash"))) commit_balance d fin rv eq_refl More)as(mid & Hash & After).
destruct(copied_field_frame d mid hp 48 _ frame (path_mapped _ _ _ _ M AtD) Ad ltac:(lia) Owned Ld Hash)as(Lm & Gm & _).
assert(At:reached root start commit_balance mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:funded_heap_assertion frame mid).
{ split;[exact Lm|];exists(heap_next hp(n2w 56));split;[unfold heap_ptr_at;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(state_frame t)));rewrite End;exact(commit_balance_returns_frame _ _ _ _ _ _ M Commit At Ready After).
Qed.
End Qz15f3.

Module Qz15f4.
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
Import Qz76 Qz3 Qz15f2 Qz335 Qz334 Qz378 Qz18 Qz2ac Qze1 Qz54 Qz3ab Qzbfc Qz64f Qz5 Qz709 Qz173.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation empty_body:=(function_body guestFn_acct_empty).
Local Abbreviation get_body:=(function_body guestFn_get_account).
Definition after_optional:=match get_body with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qz15f4.

Module Qz15f5.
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
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Definition before_receipt_message:=outside_names(map strlit
["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:
forallb(cut_entry tail_marker message_entry_observer before_receipt_message)(functions guestAst)=true /\
before_cut tail_marker message_entry_observer before_receipt_message Qz1e.entry_call=true /\
before_cut tail_marker message_entry_observer before_receipt_message message_wrapper=false /\
keeps_key sk_key after_init_name message_wrapper=true /\ keeps_key sk_key after_init_name receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wrapper_after_attempt_init {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start message_wrapper en ->
exists st,reached Qz1e.entry_call start initialized_attempt_tail st /\reached initialized_attempt_tail st message_wrapper en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed & Init & Bad & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End Qz15f5.

Module Qz15f6.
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
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import Qz318 Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Definition receipt_writer_observer(p:prog 64):=match p with
|Seq(Call _ f _) _=>bool_decide(f=strlit "htab_set")
|DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get")
|_=>false end.
End Qz15f6.

Module Qz15f7.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Qz1 Qzd0 Qz362 Qz88a Qz1c Qz1c5 Qz5 Qz3 Qze7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition receipt_tag_address:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition receipt_tagged_pair:=panLang.RStruct[receipt_tag_address;Op asm.Add[loc "w";Const(n2w 1)]].
Definition receipt_plain_pair:=panLang.RStruct[loc "start";loc "w"].
Lemma receipt_tag_result {F} g val(s t:state 64 F) buf w ret:
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "w")w ->
evaluate(Seq(If g(Seq(StoreByte receipt_tag_address val)(panLang.Return receipt_tagged_pair))Skip)
(panLang.Return receipt_plain_pair),s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/
ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(returned_expression _ _ _ _ Run)as R.
cbn[receipt_plain_pair eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as <-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R).
pose proof(returned_expression _ _ _ _ R)as E;pose proof(store_byte_locals _ _ _ _ Put)as L.
left;cbn[receipt_tagged_pair receipt_tag_address eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as <-;reflexivity.
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;
destruct(eval u receipt_tagged_pair);[destruct(_<=?_)|];discriminate Bad.
Qed.

Import Parameters.
Definition receipt_encoding_result(buf:word 64)(yes no:exp 64)ret:Prop:=
yes=receipt_tagged_pair ->no=receipt_plain_pair ->64<=w2n buf ->
exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End Qz15f7.

Module Qz15f8.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Definition finish_list_tail :=
match function_body guestFn_rlp_finish_list with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import Qzaec Qz3ef Qz3f1 Qz4d.
Theorem finish_list_reserved_tail {F}(s t:state 64 F) dst h n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "hl")(n2w h) ->
has_word s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(h+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence copy _ _ _ _ eq_refl E) as(u & Copy & R).
destruct(returning_sequence header _ _ _ _ eq_refl R) as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w)) by
(unfold finish_copy_dst;cbn [eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h) by (apply frame_slot_offset;lia).
destruct(Qz156.copy_call_range s u finish_copy_dst finish_copy_source (loc "payload") _ n (proj1 M) A P
ltac:(lia) ltac:(lia) Copy) as(Lu & W).
assert(Gu:globals u=globals s) by(exact(globals_check_sound _ copy_globals_env copy eq_refl s u _ (proj1 M) Copy)).
pose proof(mapped_preserved _ _ _ _ Copy M) as Mu.
destruct(ordinary_call_exit _ _ _ _ _ Header Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(returning_list_header entry z dst val (proj1 Mu) eq_refl ltac:(lia) Call) as(k & K & _ & Gz & Z) end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn [eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64 (n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by (cbn [set_locals dec_clock] in *;lia);apply W;lia]].
Qed.

Theorem finish_list_reserved_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_end")(dst+n2w(9+n))%w ->
w2n dst+9+n+32<dimword 64 ->evaluate(function_body guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width(n2w n)+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & V & E & ->).
cbn [eval OPT_MMAP] in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v) in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s) in E.
assert(Pay:has_word st(strlit "payload")(n2w n)) by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(measure_list_continuation st z (n2w n) finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(Ds:has_word entry(strlit "dst")dst) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:has_word entry(strlit "hl")(n2w(header_width(n2w n)))) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:has_word entry(strlit "payload")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(finish_list_reserved_tail entry fin dst _ n ret Me Ds H Pn (header_width_bounds _) Fit Tail) as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qz15f8.

Module Qz15f9.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.
Import Qz5c3.
Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Definition older_words {F}(s t:state 64 F) floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma receipt_finish_call {F}(s u:state 64 F) a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(width_call(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,has_word u(strlit "w")(n2w size) /\1<=size /\w2n dst+size<=w2n endp /\
globals u=globals s /\older_words s u (w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite A,B in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:has_word entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry z dst n val M D E ltac:(lia) Run)as(-> & G & Mem).
pose proof(header_width_bounds(n2w n))as Size.
exists(header_width(n2w n)+n);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz15f9.

Module Qz15fa.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.
Import Qz15f9 Qz5c3.
Lemma receipt_data_call {F} (s u:state 64 F) dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,has_word u(strlit "w")(n2w bytes) /\1<=bytes /\w2n p+bytes<=string_frontier p /\
globals u=globals s /\older_words s u (w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end;cbn in *;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")n)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(completed_bytes_output entry z p n val M Base Nn Fit Run)as(k & Lo & Bound & -> & G & Mem).
exists k;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz15fa.

Module Qz15fb.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.
Import Qz5c3.
Lemma receipt_fixed_call {F} (s u:state 64 F) dest src width p:
mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->
has_word u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31 /\
globals u=globals s /\unchanged_around_bytes s u (w2n p)(1+width) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(access_string_output entry z p _ val M Base Nn ltac:(rewrite Id;exact Width) Fit Run)as(R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) ;congruence.
Qed.
End Qz15fb.

Module Qz15fc.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.
Import Qz5c3.
Import Qz1c Qz15fb Qz19 Qz69f.
Definition log_entry_body:=match first_loop(function_body guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition topic_source:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition topic_write:=width_call(strlit "rlp_encode_bytes")[loc "t";topic_source;Const(n2w 32)].
Definition topic_step:=Seq topic_write(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition topic_guard:=Cmp asm.Less(loc "j")(loc "nt").


Definition topic_cursor {F}(start s:state 64 F) base limit:=
mapped s /\ exists ptr,has_word s(strlit "t")ptr /\ base<=w2n ptr<=limit /\
globals s=globals start /\(forall a,w2n a+8<=base ->memory s a=memory start a) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma written_topic_cursor {F}(start s u:state 64 F) base limit:
heapEnd+31<=limit ->limit+128<dimword 64 ->topic_cursor start s base limit ->
evaluate(topic_step,s)=(None,u) ->topic_cursor start u base limit.
Proof.
intros Max Fit (M & p & P & Bound & G & Mem & Local) Run.
destruct(seq_done _ _ _ _ Run)as(x & Call & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Advance & Inc).
destruct(receipt_fixed_call s x (loc "t") topic_source 32 p M P ltac:(lia) ltac:(lia) Call)as(W & End & Gx & Writes & Kept).
assert(Px:has_word x(strlit "t")p)by(unfold has_word;rewrite Kept by discriminate;exact P).
destruct(assignment_state _ _ _ _ Advance)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Inc)as(z & _ & ->).
split;[exact(mapped_preserved _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem completed_log_topics {F}(s t:state 64 F) p limit:
mapped s ->has_word s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->
evaluate(While topic_guard topic_step,s)=(None,t) ->topic_cursor s t (w2n p) limit.
Proof.
intros M P Bound Max Fit;apply(normal_while_invariant(fun u=>topic_cursor s u (w2n p) limit) topic_guard topic_step).
- reflexivity.
- intros;assumption.
- intros; eapply written_topic_cursor;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End Qz15fc.

Module Qz15fd.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.
Import Qz5c3.
Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19 Qz15fc.
Definition copy_width k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma copy_width_effect {F} k src(s t:state 64 F) p n:has_word s(strlit src)p ->
has_word s(strlit "w")(n2w n) ->evaluate(copy_width k src,s)=(None,t) ->
t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(assignment_state _ _ _ _ E)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-;reflexivity.
Qed.
Definition log_field n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition finish_at a b:=width_call(strlit "rlp_finish_list")[loc a;loc b].
Definition log_data:=width_call(strlit "rlp_encode_bytes")[loc "r";log_field 24;log_field 32].
Definition finish_log_row:=Seq(finish_at "tstart" "t")(Seq(copy_width "r" "tstart")
(Seq log_data(Seq(copy_width "r" "r")(Seq(finish_at "q" "r")(Seq(copy_width "q" "q")
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint after_loop(p:prog 64):option(prog 64):=match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>after_loop q
|Seq(While _ _) q=>Some q
|Seq _ q=>after_loop q|_=>None end.


Theorem finished_log_row {F}(s t:state 64 F) row topics endp:
mapped s ->has_word s(strlit "q")row ->has_word s(strlit "tstart")topics ->has_word s(strlit "t")endp ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->
evaluate(finish_log_row,s)=(None,t) ->
exists q,has_word t(strlit "q")q /\w2n row<=w2n q<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(seq_done _ _ _ _ Run)as(a & Finish & Tail);destruct(seq_done _ _ _ _ Tail)as(b & Inc & Tail2).
destruct(receipt_finish_call s a (loc "tstart")(loc "t") topics endp M T E R1 ltac:(lia) Finish)as(n & Wa & N & End & Ga & A & La).
assert(Ta:has_word a(strlit "tstart")topics)by(unfold has_word;rewrite La by discriminate;exact T).
pose proof(copy_width_effect "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in *.
assert(B:has_word b(strlit "r")pa)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply frame_slot_offset;lia).
assert(Qb:has_word b(strlit "q")row)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(seq_done _ _ _ _ Tail2)as(c & Data & Tail3);destruct(seq_done _ _ _ _ Tail3)as(d & Inc2 & Tail4).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Finish M).
destruct(receipt_data_call b c (loc "r")(log_field 24)(log_field 32) pa Ma B ltac:(lia) Data)as(k & Wc & K & Bound & Gc & C & Lc).
unfold string_frontier in Bound.
assert(Rc:has_word c(strlit "r")pa)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in *.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply frame_slot_offset;lia).
assert(Rd:has_word d(strlit "r")pc)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:has_word d(strlit "q")row)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(seq_done _ _ _ _ Tail4)as(e & Compact & Tail5);destruct(seq_done _ _ _ _ Tail5)as(f & Inc3 & Inc4).
destruct(receipt_finish_call d e (loc "q")(loc "r") row pc (mapped_preserved _ _ _ _ Data Ma) Qd Rd ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Qe:has_word e(strlit "q")row)by(unfold has_word;rewrite Le by discriminate;exact Qd).
pose proof(copy_width_effect "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(assignment_state _ _ _ _ Inc4)as(z & _ & ->).
exists(row+n2w h)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End Qz15fd.

Module Qz15fe.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Theorem completed_log_row {F}(s t:state 64 F) q:
mapped s ->has_word s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(log_entry_body,s)=(None,t) ->
exists next,has_word t(strlit "q")next /\w2n q<=w2n next<=heapEnd+49 /\globals t=globals s /\older_words s t (w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Run)as(logval & z & _ & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(r & z1 & Read & Run2 & ->).
set(u:=set_var(strlit "log")logval s)in *.
assert(Qu:has_word u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(increment_eval _ _ _ _ Qu)in Read;injection Read as <-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in *.
assert(R:w2n r=w2n q+9)by(unfold r;apply frame_slot_offset;lia).
destruct(normal_bind _ _ _ _ _ _ _ Run2)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & Tail & ->).
change(OPT_MMAP(eval b)[loc "r";log_field 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:has_word b(strlit "r")r)by(unfold b;at_words).
cbn [OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(log_field 0))as[src|]in Args;[|discriminate Args];injection Args as <-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with (code b) in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")r)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_string_output entry mid r (n2w 20) val M D Nn ltac:(change(9<=20<=55);lia) ltac:(lia) Call)as(Val & Fit & G & W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in *.
destruct(seq_done _ _ _ _ Tail)as(d & Advance & Decl).
assert(Rc:has_word c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:has_word c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(copy_width_effect "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in *.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply frame_slot_offset;lia).
destruct(normal_decl _ _ _ _ _ _ Decl)as(v & z2 & V & Decl2 & ->);assert(Vr:has_word d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as <-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in *.
destruct(normal_decl _ _ _ _ _ _ Decl2)as(v & z3 & V & Decl3 & ->).
assert(Re:has_word e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(increment_eval _ _ _ _ Re)in V;injection V as <-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in *.
destruct(normal_decl _ _ _ _ _ _ Decl3)as(nt & z4 & _ & Decl4 & ->).
destruct(normal_decl _ _ _ _ _ _ Decl4)as(j & z5 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq(While topic_guard topic_step)finish_log_row,head)=(None,z5))in Both.
destruct(seq_done _ _ _ _ Both)as(v & Loop & Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply frame_slot_offset;lia).
assert(Hp:has_word head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:has_word head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:has_word head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Call M).
destruct(completed_log_topics head v ptr (heapEnd+40) Mh Hp ltac:(lia) ltac:(lia) ltac:(lia) Loop)
as(Mv & endp & End & Interval & Gv & Mem & Local).
assert(Qv:has_word v(strlit "q")q)by(unfold has_word;rewrite Local by discriminate;exact Hq).
assert(Tv:has_word v(strlit "tstart")ts)by(unfold has_word;rewrite Local by discriminate;exact Ht).
destruct(finished_log_row v z5 q ts endp Mv Qv Tv End ltac:(lia) ltac:(lia) ltac:(lia) Finish)as(next & Result & Bound & Gz & Old).
exists next;split;[repeat (apply leave_word;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End Qz15fe.

Module Qz15ff.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Definition bloom_bits:=match first_loop(function_body guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_guard:=Cmp asm.Less(loc "idx")(Const(n2w 6)).


Lemma bloom_bit_frame {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(bloom_bits,s)=(None,t) ->has_word t(strlit "bloom")bloom /\older_words s t (w2n bloom).
Proof.
intros B Fit Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(bit & z & _ & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(index & z1 & _ & Run2 & ->).
destruct(normal_decl _ _ _ _ _ _ Run2)as(byte & z2 & Shift & Run3 & ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in * end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn [eval loc]in Shift;unfold u in Shift;cbn [set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as <-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(normal_decl _ _ _ _ _ _ Run3)as(bv & z3 & _ & Stage & ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_done _ _ _ _ Stage)as(a & Store & Advance);destruct(assignment_state _ _ _ _ Advance)as(v & _ & ->).
assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:has_word head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn [eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ _ _ _ (w2n bloom+w2n offset) 1 Addr ltac:(lia) Store)as(L & _ & W).
split;[repeat (apply leave_word;[discriminate|]);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem bloom_loop_frame {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->older_words s t (w2n bloom).
Proof.
intros B Fit Run;assert(Inv:has_word t(strlit "bloom")bloom /\older_words s t (w2n bloom)).
{ refine(normal_while_invariant(fun u=>has_word u(strlit "bloom")bloom /\older_words s u (w2n bloom)) bloom_guard bloom_bits eq_refl (fun _ H=>H) _ s t _ Run).
- intros u v(U & Old) E;destruct(bloom_bit_frame u v bloom U Fit E)as(V & W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End Qz15ff.
