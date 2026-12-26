From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0011 ProofBatch0008 ProofBatch0010 ProofBatch0006 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0005 ProofBatch0012 ProofBatch0037 ProofBatch0046 ProofBatch0053 ProofBatch0054 ProofBatch0038 ProofBatch0055 ProofBatch0051 ProofBatch0025 ProofBatch0039 ProofBatch0057 ProofBatch0036 ProofBatch0023 ProofBatch0022 ProofBatch0045 ProofBatch0031 ProofBatch0018 ProofBatch0021 ProofBatch0014 ProofBatch0013 ProofBatch0043 ProofBatch0056 ProofBatch0035 ProofBatch0024 ProofBatch0040 ProofBatch0044 ProofBatch0047 ProofBatch0034 ProofBatch0026 ProofBatch0009 ProofBatch0033 ProofBatch0027 ProofBatch0030 ProofBatch0028 ProofBatch0029 ProofBatch0020 ProofBatch0052 ProofBatch0048 ProofBatch0032 ProofBatch0042 ProofBatch0041 ProofBatch0049.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.combin Require combin.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qzf80.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze20 Qze3d Qze39 Qze3c Qz66e Qz66d Qz679 Qzdea.
Import Qzf11.
Import Qz561 Qzf7f Qzf12.
Definition supported_set_key tab ord cap key hp size :=
relative_table_key tab ord cap key hp size \/ (w2n heap_limit<=w2n key /\w2n key+size<=dimword 64).
Lemma supported_query_separation {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->
w2n hp<=w2n heap_limit ->supported_set_key tab ord cap key hp size ->
separated_query tab ord cap key size /\w2n key+size<=dimword 64.
Proof.
intros Lay End Al Limit [Rel|(High & Fit)].
- destruct(relative_key_query s tab hp ks ns ord pos cap key size stride Lay End Al Rel)as(Sep & _ & Room & _);split;[exact Sep|pose proof(w2n_lt hp);lia].
- split;[left;unfold key_above_table;lia|exact Fit].
Qed.
Theorem public_set_supported_key {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key tab(array_order a)(array_capacity a)key hp size ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size R H Al Lim [Rel|(High & Fit)] M T K V Run.
- exact(public_set_relative_key s t hp r key value ret R H Al Lim Rel M T K V Run).
- exact(public_set_high_key s t hp r key value ret R H Al Lim High Fit M T K V Run).
Qed.
End Qzf80.

Module Qzf81.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qz4b Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qz6b5 Qz6b3 Qzd66 Qzd6c Qzf77 Qzefa Qze49 Qz9fa Qz889 Qzc30 Qz9f7.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13 Qzf76 Qz562 Qz66e.
Import Qzf80.
Theorem runtime_supported_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Layout & _).
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(public_set_supported_key s t hp r key (Word value) ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(runtime_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(runtime_relocated_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.
Theorem runtime_relative_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
relative_table_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
exact(runtime_supported_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit (or_introl Rel) M T K V Run).
Qed.
End Qzf81.

Module Qzf82.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qze52 Qze53 Qze20 Qze55 Qze49.
Import Qzdec.
Import Qze56 Qze57 Qz843.
Import Qze58 Qzefc.
Import Qzf10 Qzf11 Qzf12 Qzf13 Qzdea.
Import Qzf80.
Theorem supported_set_with_peer {F}(s t:state 64 F)hp r peer child key value ret:
truncate_row s hp r ->truncate_row s hp peer ->apart_from(instance_segments peer)r ->
frame_record child ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->supported_set_key (table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->load_table(memory t)child off=load_table(memory s)child off) /\
exists stop target,w2n hp<=w2n stop /\table_address target=table_address r /\table_bytes target=table_bytes r /\
truncate_row t stop target /\truncate_row t stop peer /\apart_from(instance_segments peer)target /\
apart_from(fun b n=>b=child /\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base & Width0 & Wide & Min & Ak & An & Ao & End0 & pos0 & z & ls & slots0 & Lay0 & _) & _).
destruct(supported_query_separation s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Limit Relative)as(Sep0 & KeyFit).
pose proof(public_separated_key_frame s t hp r key value ret R Ptr Limit Sep0 KeyFit M T K V Run)as W.
pose proof P as((PB & PW & PS & PC) & _).
assert(Pt:truncate_row t hp peer).
{ apply(truncate_row_segments s t hp peer P (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ PC PB PS b len Seg)as(Low & Len & Top).
exact(W b len c (or_intror(conj Low(conj Len Top)))(proj1(apart_as_segments _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low & Hi & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold load_table;f_equal;apply(W child 280 _).
+ left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(proj1(apart_as_segments _ _)(older_instance_apart_child s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+ unfold contained_word;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(public_set_supported_key s t hp r key (Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns & ord & stop & H & Align & New)].
+ pose proof(older_instance_apart_child t heap_limit r child(proj1(truncate_row_heap_limit t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+ set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_ & _ & _ & Min2 & Ak2 & An2 & Ao2 & End & pos & next & live & slots & Layout & _).
pose proof Layout as((_ & NR & _) & _ & KN & _).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(older_instance_apart_child t heap_limit q child(proj1(truncate_row_heap_limit t stop q New))(proj1 Fr))as Child.
pose proof(relocated_sibling_apart s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(widen_truncate_row t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qzf82.

Module Qzf83.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Definition warm_relative_key {F}(s:state 64 F) tab key :=
exists hp,heap_ptr_at s hp /\supported_set_key tab (load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80)) key hp 20.
Theorem relative_warm_set {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) (start & Start & Rel) Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Tab,Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(runtime_supported_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) a hp key value ret Tables (or_introl eq_refl) Field Ra H Al Limit Rel M Tab K V Run)as(stop & tgt & Hp & Span & _ & _ & _ & New & Regions).
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop2 & H2 & Sal & _).
unfold heap_ptr_at in H2,Hp;rewrite Hp in H2;injection H2 as <-.
destruct(supported_set_with_peer s t hp a b root key value ret Ra Rb Apart Fr H Al Limit Rel M Tab K V Run)as(_ & roof & target & _ & Ta & Tw & RaT & RbT & SepT & ChildT).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & MsgEnd & _).
apply(Regions fence (w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:ordered_arenas stop fp top).
{ destruct Ord as(Bs & Lm & Floor & ArenaOrder & Ceiling & Al0 & AlF & AlT);unfold heap_ptr_at in H;rewrite Hp0 in H;injection H as <-;unfold ordered_arenas;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n heap_limit)with scratchStart;repeat split;assumption ||lia. }
split;[exists stop,fp,top;split;[unfold arena_pointers;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f & u & Fptr & U & Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold active_child;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w & W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists target,b;split;[exact New|split].
+ exists roof;unfold child_access_rows,load_table;rewrite Ta,Tw;rewrite !(Word root Fr) by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj SepT(conj ChildT Cb)))))))).
+ unfold child_message_links,load_table in *;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qzf83.

Module Qzf84.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Definition warm_key_position {F}(s:state 64 F) tab key :=
scratchStart<=w2n key \/ separated_query tab (load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80)) key 20.
Theorem positioned_warm_set_with_room {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
table_insertion_space s tab ->warm_key_position s tab key ->w2n key+20<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) Space HighKey Fit Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
assert(Sep:separated_query(table_address a)(array_order(table_arrays_at a))(array_capacity(table_arrays_at a))key(table_bytes a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite <-Addr in Rel. destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold key_above_table;change(w2n(array_order(table_arrays_at a))+(array_capacity(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite <-Wa in Fit;pose proof(separated_set_with_room s t hp a key (Word value) ret Ra Space Sep Fit M Tab K V Run)as RaT.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Hp & Sal & Span).
pose proof(widen_truncate_row t hp stop a (proj1 Span) RaT)as NewA.
pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(runtime_member_after_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) a hp stop Tables (or_introl eq_refl) Field H Hp Sal Span Ready(proj1 NewA) D Byte (Keys (strlit "bs") ltac:(cbn;auto)) (Keys (strlit "ts") ltac:(cbn;auto)) (fun base len addr Bounds=>Keep base len addr(or_intror Bounds)))as(New & Regions).
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }
assert(RbT:truncate_row t hp b).
{ apply(truncate_row_segments s t hp b Rb D Byte);intros base len addr Seg.
destruct(proj1 Rb)as(Bb & _ & Wd & Cb0);apply(Keep base len addr(or_intror(reusable_table_contents_segments s hp _ _ _ _ Cb0 Bb Wd base len Seg))(proj1(apart_as_segments _ _)Apart base len Seg)). }
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & MsgEnd & _).
apply(Regions fence (w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:ordered_arenas stop fp top).
{ destruct Ord as(Bs & Lm & Floor & Order & Ceiling & Al0 & AlF & AlT);unfold heap_ptr_at in H;rewrite Hp0 in H;injection H as <-;unfold ordered_arenas;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n heap_limit)with scratchStart;repeat split;assumption ||lia. }
split;[exists stop,fp,top;split;[unfold arena_pointers;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f & u & Fptr & U & Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold active_child;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w & W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+ exists hp;unfold child_access_rows,load_table;rewrite !(Word root Fr) by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+ unfold child_message_links,load_table in *;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qzf84.

Module Qzf85.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qz684 Qz2a0 Qza12 Qz1a6 Qz183 Qz7f.
Import Qzf74 Qzf0f.
Import Qzf83 Qzf84 Qzf75.
Definition supported_warm_entry {F}(s:state 64 F) ev :=
let tab:=load_table(memory s)ev 168 in root_known_empty s tab \/
(table_insertion_space s tab /\exists key,has_word s(strlit "addr")key /\warm_key_position s tab key /\w2n key+20<=dimword 64) \/
(exists key,has_word s(strlit "addr")key /\warm_relative_key s tab key).

Theorem warm_account_setup {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
frame_record child ->frame_record root ->mapped s ->
message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
supported_warm_entry s child ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
message_setup_state t child rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=load_table(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(scalar_frame_access s child 168 M Fr);[lia|reflexivity]).
pose proof(load_cell_word s child 168)as Slot.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:message_setup_state en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:message_setup_state fin child rec root bs pl rows n bo arr tx log builder msg fence first).
{ destruct Empty as[Z|[(Space & addr & Addr & High & Fit)|(addr & Addr & Relative)]].
- exact(first_warm_account_setup en fin child rec root bs pl rows n bo arr tx log builder msg fence first (Word(n2w 1)) rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
exact(positioned_warm_set_with_room en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
exact(relative_warm_set en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exact(message_setup_same fin t child rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)FrT)(f_equal (@memaddrs _ _)FrT)(f_equal (@be _ _)FrT)Post).
Qed.




Lemma masked_warm_entry {F}(s:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")(ev+n2w 240)%w ->supported_warm_entry s ev.
Proof.
intros(Floor & Roof & _) ((hp & fp & top & (Hp & _) & _) & _) Addr.
right;right;exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzf85.

Module Qzf86.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import finite_map.
Import asm.
Import Qz50 Qz1 Qz3 Qz5.
Open Scope N_scope.
Local Opaque evaluate.

Lemma empty_expansion_returns {F}(s t:state 64 F)ret:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as _ <-;reflexivity.
Qed.
End Qzf86.

Module Qzf87.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz7e Qz51 Qz45b Qz45f Qz460.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz50 Qz31f Qz63.
Import Qz1 Qzf6b Qz3e Qz159.
Fixpoint keeps_operand_on_descent key (leaf:prog 64->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b=>framed key a && (keeps_operand_on_descent key leaf a && keeps_operand_on_descent key leaf b)
|If _ a b=>keeps_operand_on_descent key leaf a && keeps_operand_on_descent key leaf b
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(name=key)) &&keeps_operand_on_descent key leaf q
|_=>true end.
Lemma distinct_operand (k j:mlstring): negb(bool_decide(k=j))=true ->k<>j.
Proof. intros N ->;assert(T:bool_decide(j=j)=true)by(apply bool_decide_spec;reflexivity);rewrite T in N;discriminate. Qed.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(key:mlstring)(w:word 64).
Definition operand_invocation site f args:=forall x b ls rt rv t,reached root start site x ->P x ->has_word x key w ->
Qz7e.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Section key_leaves.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->has_word x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->operand_invocation site f args.
Theorem operand_leaf_check_sound p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t,reached root start p x ->P x ->has_word x key w ->evaluate(p,x)=(None,t) ->P t.
Proof.
induction p;cbn [fallthrough_check keeps_operand_on_descent];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t R Px Key E;exact(leaves q H x t R Px Key E)|]end;try discriminate.
- intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
apply(IHp2 B KB z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold has_word;rewrite(framed_sound key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as <-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check (conj eq_refl eq_refl) x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:Qz7e.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u At);[apply(transfer z en eq_refl)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End key_leaves.
Hypothesis leaves:forall q,leaf q=true ->fallthrough_preserves root start P q.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->operand_invocation site f args.


End preservation.
End Qzf87.

Module Qzf88.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Lemma warm_actual_operand {F}(x:state 64 F) name addr p ls rt:
mapped x ->has_word x name addr ->
Qz7e.entry_call x(strlit "warm_address")[Var Local name]p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros M Key (vs & Args & Look & _).
cbn[extra.OPT_MMAP eval] in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qzf88.

Module Qzf89.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf86.
Definition post_price_allow f:=setup_read_or_effect f &&
negb(bool_decide(f=strlit "warm_address")||bool_decide(f=strlit "calculate_delegation_cost")).


Lemma ordinary_setup_leaf {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
setup_leaf q=true ->fallthrough_preserves(setup_prefix op)s(fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first)q.
Proof.
intros M Fr Root Sep Q x t At Px Run;apply orb_true_iff in Q as[Store|Read].
+ destruct q;try discriminate Store;eapply setup_store_step;[exact Fr|exact Root|exact Sep|exact Store|exact Px|exact Run|exact Logic.I].
+ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x t None (path_code _ _ (proj1 M) _ _ At) Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(message_setup_same x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
End Qzf89.

Module Qzf8a.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Import Qzde9 Qzf1b.
Theorem fresh_heap_setup {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:
frame_record ev ->frame_record root ->table_heap_frame s t hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr Heap Keys High ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & Links).
pose proof(runtime_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Heap)as New.
destruct Heap as[H Hp Sal Span Bg Tg D Byte Low].
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(dispatch_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first root floor a b hp Tables H Rows Links D Byte (fun addr B _=>Low addr B)(fun i I=>Word root Fr i ltac:(lia)))as(Rt & Lt).
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i B;destruct Tables as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & Roof & Above & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Updated:ordered_arenas stop fp top).
{ destruct Ord as(Bs & Lm & Floor & ArenaOrder & Ceiling & Al0 & AlF & AlT);unfold heap_ptr_at in H;rewrite Hp0 in H;injection H as <-;unfold ordered_arenas;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n heap_limit)with scratchStart;repeat split;assumption ||lia. }
split;[exists stop,fp,top;split;[unfold arena_pointers;split;[exact Hp|rewrite !Keys by discriminate;auto]|exact Updated]|split;[destruct Ar as(f & u & Fptr & U & Ge);exists f,u;rewrite !Keys by discriminate;auto|split]].
- split;[unfold active_child;rewrite Keys by discriminate;exact Ev|split;[rewrite Keys by discriminate;exact Cur|split;[destruct Empty as(w & W);exists w;rewrite Keys by discriminate;exact W|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite !Keys by discriminate;auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;exact(conj New(conj(ex_intro _ hp Rt)Lt)).
Qed.
End Qzf8a.

Module Qzf8b.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Import Qzde9 Qzf1b.
Import Qzf83.
Lemma fresh_address_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp+20<=w2n stop ->
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->
warm_relative_key t(load_table(memory t)ev 168)hp.
Proof.
intros (Floor & Roof & _) (_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B) Hp Ht Size Low High.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Header & _).
pose proof Lay as((HL & NR & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
assert(Handle:load_table(memory t)ev 168=table_address a).
{ unfold load_table;rewrite High;[change(load_table(memory s)ev 168=table_address a);congruence|].
change(w2n ev+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists stop;split;[exact Ht|left;right;split;[|auto]].
rewrite Handle;unfold load_table,key_above_table;rewrite !Low by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
unfold gas_cell in Order,Cap;rewrite Order,Cap;cbn[theWord];rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);exact End.
Qed.
End Qzf8b.

Module Qzf8c.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Import Qzde9 Qzf1b.
Import Qz159 Qz2a0 Qzf8a Qze85 Qz14f Qza4 Qz17e Qz684 Qze5.
Definition copy_twenty name(src:exp 64):prog 64:=
panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=
DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:
mapped s ->has_word s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 20.
Proof.
intros M Key Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z dst 20 ret eq_refl eq_refl ltac:(reflexivity) Room Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[change(globals(state_frame t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(state_frame t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qzf8b Qzf83.
Theorem returning_alloc_copy_key {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,heap_ptr_at s hp /\ aligned 3 hp /\w2n hp+24<=w2n stop /\heap_ptr_at u stop /\
warm_relative_key u(load_table(memory u)ev 168)hp /\has_word u name hp /\P u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp & fp & top & (Ptr & _) & Ord) & _).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Fresh:P u).
{ apply(fresh_heap_setup s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,heap_next;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
assert(Key:warm_relative_key u(load_table(memory u)ev 168)hp).
{ apply(fresh_address_key s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Live Ptr S ltac:(lia));intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|left;exact B|exact(f_equal(fun m=>m q)Mem)|right;change(w2n stop<=scratchStart)in Limit;lia]. }
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|split;[exact Key|split;[unfold has_word;rewrite Names;exact K|split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]]]]].
Qed.
Theorem returning_alloc_copy {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,heap_ptr_at s hp /\ aligned 3 hp /\w2n hp+24<=w2n stop /\heap_ptr_at u stop /\
has_word u name hp /\P u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Fr R P Live Run;destruct(returning_alloc_copy_key s t name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret M Fr R Live Run)as(h & stop & u & last & Hp & Al & Room & Ptr & _ & Tail).
exists h,stop,u,last;exact(conj Hp(conj Al(conj Room(conj Ptr Tail)))).
Qed.
End Qzf8c.

Module Qzf8d.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Import Qzde9 Qzf1b.
Import Qz2a0 Qzf8a Qze85 Qz14f Qza4 Qz17e Qz684 Qze5.
Import Qz464 Qzf8c Qz159 Qzf6b.
Definition cost_program:=function_body guestFn_calculate_delegation_cost.
Definition cost_validate:=match cost_program with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition cost_decision:=match cost_validate with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition cost_guard:=match cost_decision with Seq g _=>g|_=>panLang.Skip end.
Definition cost_buffer:=match cost_decision with Seq _ b=>b|_=>panLang.Skip end.
Definition cost_query:=match cost_buffer with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition cost_src:exp 64:=Op Add[RField 0(Var Local(strlit "code"));panLang.Const(n2w 3)].
Example cost_buffer_shape:cost_buffer=alloc_copy_twenty(strlit "da")cost_src cost_query.
Proof. reflexivity. Qed.
Example delegation_readers:arithmetic_reader 12(strlit "is_valid_delegation")=true /\
arithmetic_read_only(arithmetic_reader 12)cost_guard=true /\arithmetic_read_only(arithmetic_reader 12)cost_query=true.
Proof. vm_compute;auto. Qed.
Theorem delegation_from_code {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz7e.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(message_setup_same mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B (Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(returning_alloc_copy after fin (strlit "da")cost_src cost_query ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)
as(hp & stop & u & out & _ & _ & _ & _ & _ & Pu & R & Q & Eq).
apply(Same out fin Eq);exact(Read cost_query u out _ (path_mapped _ _ _ _ Ma R) Pu (proj2(proj2 delegation_readers)) Q).
Qed.
End Qzf8d.

Module Qzf8e.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Import Qzde9 Qzf1b.
Import Qz2a0 Qzf8a Qze85 Qz14f Qza4 Qz17e Qz684 Qze5.
Import Qz464 Qzf8c Qz159 Qzf6b.
Import Qzf8d.
Definition pricing_result(tag:N)name(fee:N):exp 64:=
panLang.RStruct[panLang.Const(n2w tag);Var Local name;panLang.Const(n2w fee)].
Lemma pricing_return {F}(s t:state 64 F)tag name fee ret:
evaluate(panLang.Return(pricing_result tag name fee),s)=(Some(panSem.Return ret),t) ->
exists addr,FLOOKUP(locals s)name=Some addr /\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)].
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body pricing_result eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)name)as[v|]eqn:L in E;cbn in E;try discriminate E;destruct(_<=?_)in E;[injection E as <- _;exists v;auto|discriminate E].
Qed.
Lemma pricing_branch {F}(s t:state 64 F)g tag name fee r:
evaluate(If g(panLang.Return(pricing_result tag name fee))panLang.Skip,s)=(r,t) ->
(r=None ->t=s) /\ (forall ret,r=Some(panSem.Return ret) ->exists addr,FLOOKUP(locals s)name=Some addr /\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)]).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]in E;try solve[injection E as <- <-;split;intros;discriminate].
destruct(negb _)in E.
- split;[intros ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)in E;[destruct(_<=?_)in E|];discriminate E|intros ret ->;eapply pricing_return;exact E].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;split;[auto|intros;discriminate].
Qed.
Lemma cost_guard_zero {F}(s t:state 64 F)ret:evaluate(cost_guard,s)=(Some(panSem.Return ret),t) ->
exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)].
Proof.
intro E;change(evaluate(If (Cmp Equal (Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(pricing_result 0(strlit "addr")0))panLang.Skip,s)=(Some(panSem.Return ret),t))in E.
destruct(proj2(pricing_branch _ _ _ _ _ _ _ E)ret eq_refl)as(addr & _ & ->);eauto.
Qed.
Lemma cost_query_key {F}(s t:state 64 F)hp ret:
has_word s(strlit "da")hp ->evaluate(cost_query,s)=(Some(panSem.Return ret),t) ->
exists fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord hp;ValWord(n2w fee)].
Proof.
intros Key E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & last & Args & Look & Run & Tail & Exit).
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Km:has_word mid(strlit "da")hp)by(apply bind_other;[discriminate|exact Key]).
change(evaluate(Seq(If (Cmp NotEqual (Var Local(strlit "warm"))(panLang.Const(n2w 0)))(panLang.Return(pricing_result 1(strlit "da")100))panLang.Skip)(panLang.Return(pricing_result 1(strlit "da")3000)),mid)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(If _ _ _,mid))as[[r|]u]eqn:G in Tail.
- injection Tail as -> <-;destruct(proj2(pricing_branch _ _ _ _ _ _ _ G)ret eq_refl)as(a & A & ->);exists 100;unfold has_word in Km;congruence.
- pose proof(proj1(pricing_branch _ _ _ _ _ _ _ G)eq_refl)as ->.
destruct(pricing_return _ _ _ _ _ _ Tail)as(a & A & ->);exists 3000;unfold has_word in Km;congruence.
Qed.
End Qzf8e.

Module Qzf8f.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qze1e Qze48 Qzf73 Qzded Qze55 Qzd6b Qz6b0 Qz161 Qz9fd Qz67b Qzd68 Qz4ab Qzd8a.
Import Qzf75 Qzf13 Qz562 Qz561 Qzf76 Qzf78 Qzd6c Qze58 Qz4b Qzdea Qz9f7.
Import Qz186 Qz183 Qz17c.
Import Qzf11 Qzf12 Qzf81 Qzf14.
Import Qzf80 Qzf82.
Import Qzde9 Qzf1b.
Import Qz2a0 Qzf8a Qze85 Qz14f Qza4 Qz17e Qz684 Qze5.
Import Qz464 Qzf8c Qz159 Qzf6b.
Import Qzf8e Qzf8d Qzf83.
Definition priced_address {F}(s:state 64 F)ev ret:=
(exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)]) \/
exists key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] /\warm_relative_key s(load_table(memory s)ev 168)key.
Lemma priced_address_data {F}(s t:state 64 F)ev ret:
memory_globals t=memory_globals s ->priced_address s ev ret ->priced_address t ev ret.
Proof.
intros E [Z|(key & fee & R & hp & Hp & Rel)];[left;exact Z|right;exists key,fee;split;[exact R|exists hp]].
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
unfold heap_ptr_at in *;rewrite Mem,Gl;auto.
Qed.
Theorem delegation_returns_placed_address {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz7e.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->priced_address t ev ret.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(priced_address_data last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(message_setup_same mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B (Same z mid eq_refl Pz))).
apply(priced_address_data fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;left;exact(cost_guard_zero gate after ret Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(returning_alloc_copy_key after fin (strlit "da")cost_src cost_query ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)
as(hp & stop & u & out & _ & _ & _ & _ & Placed & Key & Pu & R & Q & Eq).
apply(priced_address_data out fin ev ret (f_equal (@memory_globals _)Eq)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_query (proj2(proj2 delegation_readers)) u out _ (proj1(path_mapped _ _ _ _ Ma R)) Q)as Data.
apply(priced_address_data u out ev ret Data);right;destruct(cost_query_key u out hp ret Key Q)as(fee & V);exists hp,fee;auto.
Qed.
End Qzf8f.

Module Qzf90.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
warm_relative_key s(load_table(memory s)ev 168)key ->warm_relative_key t(load_table(memory t)ev 168)key.
Proof.
intros Fr (_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B) Gl Mem (hp & Hp & Rel).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((HL & NR & _) & _) & _).
assert(Tab:load_table(memory s)ev 168=table_address a)by congruence.
assert(Hd:load_table(memory t)ev 168=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i [<-|[<-|[]]] E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(table_address a)i=load_table(memory s)(table_address a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold heap_ptr_at;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Theorem delegation_charge_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->warm_relative_key s(load_table(memory s)ev 168)key ->evaluate(delegation_charge,s)=(None,t) ->
P t /\warm_relative_key t(load_table(memory t)ev 168)key /\locals t=locals s.
Proof.
intros M Fr Root Geo P Live Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(state_frame t)=globals s);rewrite Frame;exact(setup_helper_globals en z _ _ (or_intror eq_refl)(proj1 M) Run)).
assert(Mem:forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(state_frame t)addr=memory s addr);rewrite Frame.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) (proj1(proj1(proj2(proj2 Live)))) (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl Away). }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Run). }
split;[|exact(conj(gas_keeps_warm_key s t ev rec root bs pl rows n bo arr tx log builder msg fence first key Fr Live Gl Mem Key)Loc)].
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(message_setup_slot_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B);[|exact Live].
intros addr Apart;apply Mem;intros i [<-|[<-|[]]];apply Apart;cbn;auto.
Qed.
End Qzf90.

Module Qzf91.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzf90 Qzf8e.
Definition delegated_warm:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "code_address")].
Definition delegation_gate:prog 64:=If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip.
Lemma delegated_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(message_setup_same z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
apply(warm_account_setup en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run].
Qed.
Theorem priced_gate_setup {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->P t.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Live.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
refine(delegated_warm_key mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm _ At E).
unfold has_word;now rewrite L.
Qed.
End Qzf91.

Module Qzf92.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.


Lemma entered_setup_site {F} root(start x:state 64 F)site f args p ls rt:
reached root start site x ->calls_here site f args ->Qz7e.entry_call x f args p ls rt ->
reached root start p(set_locals ls(dec_clock x)).
Proof. intros R Here E;eapply reached_child;[exact R|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact E|eapply bound_run;exact E]. Qed.
End Qzf92.

Module Qzf93.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzf90 Qzf8e.
Import Qzf91 Qzf8d Qzf92 Qz903.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq delegation_gate rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End Qzf93.

Module Qzf94.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.

Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzf90 Qzf8e.
Import Qzf70 Qzf87 Qzf89 Qzf93.
Definition original_warm name:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local name].
Lemma original_warm_returns {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s name(ev+n2w 240)%w ->evaluate(original_warm name,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:P en)by exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(message_setup_same z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
exact(warm_account_setup en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen (masked_warm_entry en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr) Run).
Qed.
Fixpoint after_warm_tail(p:prog 64):prog 64:=
match p with
|Dec _ _ _ q|Seq _ q=>after_warm_tail q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "calculate_delegation_cost")
then match q with Dec _ _ _ (Seq _ rest)=>rest|_=>panLang.Skip end else after_warm_tail q
|_=>panLang.Skip end.
Definition lookup_tail op:=after_warm_tail(setup_prefix op).
End Qzf94.

Module Qzf95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz94e Qz255 Qz19d Qz191 Qz248 Qz2bf Qz2f5 Qz352 Qz123 Qz51 Qz5 Qz3 Qz7e Qz473 Qz2b8 Qza5 Qz46 Qze5 Qz49 Qzdb Qz96c Qz843.
Open Scope N_scope.
Import Qz1a2 Qz256 Qzc Qz10 Qz1 Qz96d Qz96f Qz94b Qz96b Qz2cd Qz4c1 Qz249 Qz4c7 Qz4c8 Qz2f4 Qz431 Qz31f Qz2b7 Qz1b ProtectedGlobal Qz2a5 Qz2b8 Qz2a6 Qz198 Qz1a6 Qz63 Qz2c8.
Import asm.
Import panLang.
Import Qz4c5 Qz31f Qz7f Qz4c7.
Import Qz976 Qz970 Qz4a.
Definition expand_body:=function_body guestFn_extend_memory.
Definition expand_slot (a e:exp 64):=match a with Op Add [Var Global k;Const w]=>bool_decide(k=strlit "ev")&&(bool_decide(w=n2w 32)||bool_decide(w=n2w 40))|_=>false end.
Definition expand_mark (p:prog 64):=match p with Store a e=>expand_slot a e|_=>false end.
Definition expand_helpers:=Eval vm_compute in grow_preparation 12 (List.map strlit ["frame_mem_alloc";"memzero"]).
Definition expand_member:=member_name expand_helpers.
Definition alloc_helpers:=Eval vm_compute in grow_preparation 12 [strlit "frame_mem_alloc"].
Definition alloc_member:=member_name alloc_helpers.
Example expand_helpers_closed:forallb(excluded_entry expand_mark expand_member)(functions guestAst)=true /\
forallb(excluded_entry any_store alloc_member)(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Example expand_syntax:
direct_writer_check expand_slot(fun _ _=>false)(fun f=>alloc_member f||bool_decide(f=strlit "memzero"))expand_body=true /\
scalar_store_scope expand_mark expand_member FEMPTY expand_body=true /\keeps_key(strlit "ev")leaves_active expand_body=true.
Proof. vm_compute;auto. Qed.
Lemma expand_slot_address a e:expand_slot a e=true ->exists i,(i=32 \/i=40) /\a=gas_addr(strlit "ev")i.
Proof. intro Q;unfold expand_slot in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K;subst;apply orb_true_iff in W as[Q|Q];apply bool_decide_spec in Q;subst;eauto.
Qed.
Definition below_frame_zeroes {F}(s:state 64 F)(ev:word 64):=forall p u args b ls rt,
reached expand_body s p u ->calls_here p(strlit "memzero")args ->Qz7e.entry_call u(strlit "memzero")args b ls rt ->
exists dst size,has_word(set_locals ls(dec_clock u))(strlit "dst")dst /\has_word(set_locals ls(dec_clock u))(strlit "n")(n2w size) /\w2n dst+size<=w2n ev.
End Qzf95.

Module Qzf96.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzd8a Qz4d4 Qz72 Qz2f8 Qz2f9 Qzde9.
Definition expansion_names:=member_name(map strlit ["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->guest_arenas s ->
evaluate(function_body guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->guest_arenas t.
Proof.
intros M A E;refine(arena_check_sound expansion_names _ (function_body guestFn_extend_memory) eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]. exact(frame_allocation_ordered (set_locals ls x) y val (proj1 Mx) Ax Run).
- assert(Fn:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct Ax as(h & fp & sp & Ptr & Ord);exists h,fp,sp;split;[unfold arena_pointers;rewrite(memzero_keeps_globals (set_locals ls x) y _ (proj1 Mx) Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit ["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:=
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\
(forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Theorem expanded_setup_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D Byte (Heap & High) (_ & (oldfp & sp & _ & SP & OldBound) & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & G).
destruct Arenas as(h & fp & top & (Hp & Fp & Top) & Ord);pose proof Ord as(_ & _ & Start & Order & Roof & _).
assert(TopS:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top))by(rewrite <-Keys by(cbn;auto 9);exact Top).
rewrite SP in TopS;injection TopS as <-.
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
assert(RFields:forall off,off=168 \/off=176 ->gas_cell t root off=gas_cell s root off).
{ intros off I;destruct Geo as[->|Later];[apply Field;cbn;intuition congruence|].
unfold gas_cell;apply High;[destruct Root as(_ & Fit & _);change(w2n root+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia| |];apply above_field_disjoint;[rewrite frame_slot_offset by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia|rewrite frame_slot_offset by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
assert(New:linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption.
intros k In;apply Keys;cbn in In|-*;tauto. }
split;[exists h,fp,sp;exact(conj(conj Hp(conj Fp Top))Ord)|split;[exists fp,sp;exact(conj Fp(conj Top(conj Order(proj2 OldBound))))|split]].
- split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & cur & cap & f & u & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper);rewrite SP in OldTop;injection OldTop as <-.
exists base,cur,cap,fp,sp;rewrite !Field by(cbn;auto 6);repeat split;auto;lia.
- split;[|exists a,b;exact New].
destruct G as(_ & (_ & Pa & Pb & _) & A & B);destruct New as(_ & (_ & Qa & Qb & _) & X & Y).
unfold child_message_links;assert(Slots:forall off,off=168 \/off=176 ->load_table(memory t)ev off=load_table(memory s)ev off).
{ intros i I;unfold load_table;f_equal;apply Field;cbn;intuition congruence. }
rewrite !Slots by auto;split;congruence.
Qed.
End Qzf96.

Module Qzf97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz94e Qz255 Qz19d Qz191 Qz248 Qz2bf Qz2f5 Qz352 Qz123 Qz51 Qz5 Qz3 Qz7e Qz473 Qz2b8 Qza5 Qz46 Qze5 Qz49 Qzdb Qz96c Qz843.
Open Scope N_scope.
Import Qz1a2 Qz256 Qzc Qz10 Qz1 Qz96d Qz96f Qz94b Qz96b Qz2cd Qz4c1 Qz249 Qz4c7 Qz4c8 Qz2f4 Qz431 Qz31f Qz2b7 Qz1b ProtectedGlobal Qz2a5 Qz2b8 Qz2a6 Qz198 Qz1a6 Qz63 Qz2c8.
Import asm.
Import panLang.
Import Qz4c5 Qz31f Qz7f Qz4c7.
Import Qz976 Qz970 Qz4a.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz461.
Import Qz2b7 Qzf71 Qzf6e Qzf6d Qz2b8 Qz2bf.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzd8a Qz4d4 Qz72 Qz2f8 Qz2f9 Qzde9.
Import Qz4c5 Qz31f Qz7f Qz4c7.
Import Qz976 Qz970 Qz4a.
Import Qzef3 Qzf95 Qzf96.


Definition expand_keeps_global k:Prop:=forallb(Qz2f5.entry_ok k expand_member)(functions guestAst)=true /\keeps_key k expand_member expand_body=true.
Example expand_preserves_keys:List.Forall expand_keeps_global expansion_global_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.



Lemma expansion_export {F}(s t:state 64 F) k rv:List.In k expansion_global_keys ->
code s=guest_table ->evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;destruct(proj1(Forall_forall _ _)expand_preserves_keys k I)as(Closed & Body);exact(run_keeps_key k expand_member Closed (expand_body,s) C Body _ t E).
Qed.
End Qzf97.

Module Qzf98.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Open Scope N_scope.







Import Qz1.
Definition expansion_tail dst len : prog 64 :=
Seq (dynamic_clear dst len)
(Seq (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen")))
(panLang.Return (panLang.Const(n2w 0)))).
End Qzf98.

Module Qzf99.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qzdb Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower (Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add [frame_slot 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match expand_body with Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq (If expansion_cond growth_arm panLang.Skip)(expansion_tail clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(frame_slot 32)(Dec(strlit "cap")One(frame_slot 40)
(Dec(strlit "nlen")One(Op Add [Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:expand_body=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
End Qzf99.

Module Qzf9a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Definition square_parts (w:word 64):word 64*word 64:=
let a:=(w && n2w 4294967295)%w in let b:=word_lsr w 32 in
let m:=word_add_carry (a*b)%w (b*a)%w (n2w 0) in
let lo:=word_add_carry (a*a)%w (word_lsl(fst m)32) (n2w 0) in
(fst lo,(b*b+(word_lsr(fst m)32+(word_lsl(snd m)32+(snd lo+n2w 0))))%w).
Lemma square_guest {F}(s t:state 64 F) w v:
has_word s(strlit "a")w ->has_word s(strlit "b")w ->
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return v),t) ->
v=panSem.RStruct[ValWord(fst(square_parts w));ValWord(snd(square_parts w))].
Proof.
intros A B E;unfold function_body in E;cbn[guestFn_mul64x64 body]in E;unfold has_word in A,B.
repeat lazymatch type of E with
| evaluate (Dec _ _ _ _,_)=_ =>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (v' & u & D & E' & _);clear E;rename E' into E;
mul_eval D A B;injection D as <-
| evaluate (Seq (Primitive _ _ _) _,_)=_ =>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (vs & v' & D & P & E');clear E;rename E' into E;
mul_eval D A B;injection D as <-;injection P as <-
end.
apply return_expr in E;mul_eval E A B;injection E as <-.
reflexivity.
Qed.

Lemma square_carry_bit (a b:word 64):snd(word_add_carry a b(n2w 0))=n2w 0 \/ snd(word_add_carry a b(n2w 0))=n2w 1.
Proof. unfold word_add_carry;cbn[snd];destruct(_ <=? _);auto. Qed.
Lemma square_high_bound (w:word 64):w2n w<=576460752303423487 ->snd(square_parts w)=n2w 0 ->w2n w<4294967296.
Proof.
intros Limit Zero;unfold square_parts in Zero;cbn[snd]in Zero.
set(b:=word_lsr w 32)in *;set(a:=(w && n2w 4294967295)%w)in *.
set(m:=word_add_carry (a*b)%w (b*a)%w (n2w 0))in *.
set(lo:=word_add_carry (a*a)%w (word_lsl(fst m)32)(n2w 0))in *.
assert(B:w2n b=w2n w/4294967296)by(unfold b;rewrite w2n_lsr;reflexivity).
assert(Hb:w2n b<=134217727)by(pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia).
assert(Sq:w2n b*w2n b<=18014398241046529)by(exact(N.mul_le_mono _ _ _ _ Hb Hb)).
assert(Mid:w2n(word_lsr(fst m)32)<=4294967295).
{ rewrite w2n_lsr;change(2^32)with 4294967296;pose proof(w2n_lt(fst m))as H;change(dimword 64)with 18446744073709551616 in H;pose proof(N.div_mod(w2n(fst m))4294967296 ltac:(discriminate));lia. }
assert(Carry:w2n(word_lsl(snd m)32)<=4294967296)by(unfold m;destruct(square_carry_bit (a*b)%w (b*a)%w)as[->| ->];vm_compute;discriminate || reflexivity).
assert(Last:w2n(snd lo)<=1)by(unfold lo;destruct(square_carry_bit (a*a)%w (word_lsl(fst m)32))as[->| ->];vm_compute;discriminate || reflexivity).
apply(f_equal w2n)in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
unfold word_add,word_mul in Zero;rewrite !w2n_n2w in Zero;change(dimword 64)with 18446744073709551616 in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
repeat rewrite N.mod_small in Zero by lia.
assert(w2n b=0)by nia;pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia.
Qed.
End Qzf9a.

Module Qzf9b.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Definition gas_ceiling_word:word 64:=n2w 18446744073709551615.
Theorem nonsaturated_memory_size {F}(s t:state 64 F)x rv:
code s=guest_table ->has_word s(strlit "size")x ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return rv),t) ->
rv<>ValWord gas_ceiling_word ->w2n x<137438953472.
Proof.
intros C X Run Finite.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & Look & WRun & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "words_of")=Some([(strlit "n",One)],(function_body guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(words_length en z x val C eq_refl WRun)as(w & -> & Len & Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & pc & ls & rt & val & z2 & u2 & Args2 & Look2 & Mul & End & _).
assert(W:has_word mid(strlit "w")w)by(apply Qz159.bind_same).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as <-.
assert(Cm:code mid=guest_table)by(unfold mid;change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,mul64_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(square_guest en z2 w val ltac:(unfold has_word;cbn[locals set_locals];change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity) eq_refl Mul)as -> end.
lazymatch type of End with evaluate(Seq(If ?g _ _) _,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1))) end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(square_parts w)=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(square_parts w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(square_parts w)=n2w 0))eqn:High.
- apply bool_decide_spec in High;pose proof(square_high_bound _ Max High);lia.
- change(Some(ValWord gas_ceiling_word)=Some rv)in Choice;injection Choice as <-;contradiction.
Qed.
End Qzf9b.

Module Qzf9c.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Definition small_expansion (v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<137438953472.

Lemma split_quote_guard {F}(s t:state 64 F)g e tail rv:
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->
eval s e=Some rv \/(eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return rv),t)).
Proof.
intro Run;destruct(guarded_returns _ _ _ (panLang.Return e) _ _ eq_refl Run)as(w & G & Branch).
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst w;auto|left;exact(returned_expression _ _ _ _ Branch)].
Qed.
Lemma words_not_lower_skipped {F}(s:state 64 F) l r:
eval s(Cmp NotLower l r)=Some(ValWord(n2w 0)) ->
exists x y,eval s l=Some(ValWord x) /\eval s r=Some(ValWord y) /\w2n x<w2n y.
Proof.
cbn[eval];destruct(eval s l)as[[[x]| |]|],(eval s r)as[[[y]| |]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n x <? w2n y)eqn:H;[intro;apply N.ltb_lt in H;exists x,y;auto|discriminate].
Qed.
Ltac quote_bind run code_at args lookup child next :=
let pc:=fresh "pc" in let ls:=fresh "ls" in let rt:=fresh "rt" in let val:=fresh "val" in
let z:=fresh "z" in let u:=fresh "u" in let vs:=fresh "vs" in
destruct(returned_bind_state _ _ _ _ _ _ _ _ run)as(vs & pc & ls & rt & val & z & u & args & lookup & child & next & _);
let G:=fresh "Guest" in assert(G:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ child);exact code_at);
lazymatch type of next with evaluate(_,?st)=_=>let mid:=fresh "mid" in set(mid:=st)in next;
change(code mid=guest_table)in G end;clear run;rename next into run.
Ltac quote_zero run := apply split_quote_guard in run;destruct run as[run|[?guard run]];
[injection run as <-;eexists _,(n2w 0);split;[reflexivity|vm_compute;reflexivity]|].
Theorem quote_one_size {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->small_expansion rv.
Proof.
intros C Run;unfold function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=guest_table)by assumption;
let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval & curout & Read & Tail & _);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=guest_table)by assumption end.
step_quote Run;step_quote Run;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_ |- _=>destruct(words_not_lower_skipped st x y H)as(before & after & Bef & Aft & Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=guest_table)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memory_gas_cost")=Some([(strlit "size",One)],(function_body guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=guest_table)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord gas_ceiling_word)by(
intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;
match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);
pose proof(nonsaturated_memory_size en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply returned_expression in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _ (panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;
cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;
try (subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE) end.
injection Run as <-;exists f,(after-before)%w;split;[reflexivity|rewrite word_sub_w2n by(apply WORD_LS;lia);lia].
Qed.
End Qzf9c.

Module Qzf9d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2a0 Qz4c Qz4d.
Definition combined_expansion (v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944.


Lemma bind_single_quote {F}(s t:state 64 F)k sh es p rv:
code s=guest_table ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),w2n d<137438953472 /\code mid=guest_table /\locals mid=locals s |+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=guest_table)by exact C end.
destruct(quote_one_size _ _ _ Ce Body)as(f & d & -> & Bound).
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem quote_two_size {F}(s t:state 64 F) rv:code s=guest_table ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->combined_expansion rv.
Proof.
intros C Run;destruct(bind_single_quote _ _ _ _ _ _ _ C Run)as(a & x & m & u & X & Cm & Lm & Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply split_quote_guard in Tail as[Early|(_ & Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as <-;exists a,x;split;[reflexivity|lia]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved & q & Read & B & _).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(bind_single_quote _ _ _ _ _ _ _ Cv After)as(b & y & m2 & u2 & Y & Cm2 & Lm2 & Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as Lv.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply split_quote_guard in Last as[Early|(_ & Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as <-;exists b,y;split;[reflexivity|lia]. }
apply returned_expression in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0) in Last;injection Last as <-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qzf9d.

Module Qzf9e.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qzf9d Qz3fb Qz431.
Definition expansion_mark(p:prog 64):=match p with Seq(If(Cmp Equal(Var Local k)_) _ _) _=>bool_decide(k=strlit "expand_by")|_=>false end.
Definition quote_helpers:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory")))
(grow_preparation 15 (source_callees(setup_prefix 244)++source_callees(setup_prefix 250))).
Definition quote_helper:=member_name quote_helpers.
Lemma quote_helpers_closed:forallb(excluded_entry expansion_mark quote_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma expansion_entry_unique {F}(s t:state 64 F):code s=guest_table ->reached expand_body s expand_body t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(p & st & Step & More)];[reflexivity|].
assert(Cst:code st=guest_table)by exact(child_code _ _ _ _ C Step).
rewrite expansion_split in Step;inversion Step;subst;exfalso;
lazymatch type of More with reached ?p ?v _ _=>assert(Safe:excludes_site expansion_mark quote_helper p=true)by(vm_compute;reflexivity);
pose proof(excluded_reach expansion_mark quote_helper quote_helpers_closed p v expand_body t Cst Safe More)as Bad;discriminate Bad end.
Qed.
Definition quote_key:=strlit "x".
Definition quote_arg:=RField 1(Var Local quote_key):exp 64.
Definition tracks_quote {F}(active:bool)(s:state 64 F):=active=true ->
exists fee d,FLOOKUP(locals s)quote_key=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944.
Fixpoint quote_path(active:bool)(p:prog 64):bool:=
if excludes_site expansion_mark quote_helper p then true else negb(expansion_mark p) &&
match p with
|Seq a b=>framed quote_key a && quote_path active a && quote_path active b
|If _ a b=>quote_path active a &&quote_path active b
|Dec k _ _ b=>negb(bool_decide(k=quote_key)) &&quote_path active b
|DecCall k _ f _ b=>quote_helper f &&
(if bool_decide(k=quote_key) then bool_decide(f=strlit "extend_memory_cost2") &&quote_path true b else quote_path active b)
|panLang.Call(Some(None,None)) f [RField i(Var Local k)]=>active &&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=quote_key)
|_=>false end.
Example handler_quote_sites:quote_path false(setup_prefix 244)=true /\quote_path false(setup_prefix 250)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzf9e.

Module Qzf9f.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Definition bounded_request {F}(s:state 64 F):=exists d,has_word s(strlit "expand_by")d /\w2n d<274877906944.
Lemma track_from_lookup {F}active(s t:state 64 F):
FLOOKUP(locals t)quote_key=FLOOKUP(locals s)quote_key ->tracks_quote active s ->tracks_quote active t.
Proof. intros E H On;destruct(H On)as(f & d & Pair & Bound);exists f,d;split;[now rewrite E|exact Bound]. Qed.
Lemma quote_bind_track {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz7e.entry_call s(strlit "extend_memory_cost2")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_quote true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(quote_two_size (set_locals ls(dec_clock s)) u _ C Run)as(f & d & -> & Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma projected_request {F}(s t:state 64 F)b ls rt:code s=guest_table ->tracks_quote true s ->
Qz7e.entry_call s(strlit "extend_memory")[quote_arg]b ls rt ->
reached b(set_locals ls(dec_clock s))expand_body t ->bounded_request t.
Proof.
intros C T (vs & Args & L & _) At;destruct(T eq_refl)as(f & d & P & Bound).
cbn[quote_arg extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite <-(expansion_entry_unique en t C At)end;exists d;split;[reflexivity|exact Bound].
Qed.
Local Opaque expansion_mark excludes_site expand_body.
Theorem quote_path_sound {F} p:forall active,quote_path active p=true ->forall(s t:state 64 F),
code s=guest_table ->tracks_quote active s ->reached p s expand_body t ->bounded_request t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site expansion_mark quote_helper p)eqn:Free end;
try solve[exfalso;pose proof(excluded_reach _ _ quote_helpers_closed _ _ _ _ C Free At)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(q & u & Step & More)];
try solve[subst;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence];
assert(Cu:code u=guest_table)by exact(child_code _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply distinct_operand in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L] R];inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu| |exact More]. apply(track_from_lookup active start0);[eapply framed_sound;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn] Id] K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(projected_request start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ quote_helpers_closed _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(excluded_reach _ _ quote_helpers_closed _ _ _ _ Cu Clean More)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate.
+ destruct(bool_decide(_=quote_key))eqn:Key in Rest.
* apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply bool_decide_spec in Fn;subst;eapply IHp;[exact Ok|exact Cu| |exact More];eapply quote_bind_track;eassumption.
* eapply IHp;[exact Rest|exact Cu| |exact More]. apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.

Corollary handler_request_bound {F}op(s t:state 64 F):(op=244 \/op=250) ->code s=guest_table ->
reached(setup_prefix op)s expand_body t ->bounded_request t.
Proof. intros[->| ->] C R;[eapply(quote_path_sound _ false(proj1 handler_quote_sites))|eapply(quote_path_sound _ false(proj2 handler_quote_sites))];[exact C|intros Bad;discriminate Bad|exact R|exact C|intros Bad;discriminate Bad|exact R]. Qed.
End Qzf9f.

Module Qzfa0.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
(* (a) Frame-field exclusion. Outside extend_memory and extend_memory_cost2 no store at a syntactic
   ev+k site touches the frame-memory fields [ev+24, ev+48) (EV_MEM, EV_MEM_LEN, EV_MEM_CAP): every
   such store's word range lies below ev+24 or at/above ev+48. Checked over the whole guest table,
   with soundness along every reach that does not enter the two expansion functions. *)
Definition fits_field(k:word 64)(n:N):bool:=(w2n k+8*n<=?24)||((48<=?w2n k)&&(w2n k+8*n<=?280)).
Definition dest_site(v:exp 64):bool:=match v with RField i(Var Local x)=>(i=?0)&&bool_decide(x=strlit "dest") |_=>false end.
Definition field_mark(p:prog 64):bool:=match p with
|panLang.Store dst v=>match ev_offset dst with Some k=>negb(if dest_site v then fits_field k 1 else
match full_bound v with Some n=>fits_field k n |None=>false end) |None=>false end
|StoreByte dst _=>match ev_offset dst with Some k=>negb((w2n k+8<=?24)||((48<=?w2n k)&&(w2n k+8<=?280))) |None=>false end
|_=>false end.
Definition dest_good(x:varname)(sh:shape):bool:=if bool_decide(x=strlit "dest") then match sh with Comb[One;One;One;One]=>true|_=>false end else true.












Local Opaque guest_table.






(* Address side: a word range [ev+k, ev+k+8n) with fits_field k n misses each frame-memory field cell. *)


Lemma one_flatten(x:v 64):shape_of x=One ->length(flatten x)=1%nat.
Proof. destruct x;cbn;intro H;try reflexivity;discriminate H. Qed.


(* (a) Every reached store at a syntactic ev+k site outside the two expansion functions misses the
   frame-memory field cells ev+24, ev+32, ev+40 (indeed every word of [ev+24, ev+48)). *)
End Qzfa0.

Module Qzfa1.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz17 Qz46 Qzdb Qz337 Qze5 Qz150 Qz2b2 Qz940 Qz2b7 Qz941.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzeea.
(* Frame-memory invariant along the frame stack. Every suspended parent's [ev+24]=mem, [ev+32]=len,
   [ev+40]=cap satisfy mem+cap <= m56 (the child_mem_mark saved at [rec+56]) and len <= cap. The
   parent's cells lie at or above ev+280 of the running frame, so they are protected cells and the
   predicate is kept by every step that keeps marked_cells. *)
Definition frame_fmi {F}(s:state 64 F)(ev fp:word 64):=exists mem len cap:word 64,
gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word len /\gas_cell s ev 40=panSem.Word cap /\
w2n mem+w2n cap<=w2n fp /\w2n len<=w2n cap.
Inductive chain_fmi {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| fmi_base ev:chain_fmi s base base ev
| fmi_link rec ev parent prev m56:w2n rec+104<=w2n ev ->frame_record ev ->w2n ev+280<=w2n prev ->
w2n prev+104<=w2n parent ->frame_record parent ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 56=panSem.Word m56 ->
frame_fmi s parent m56 ->chain_fmi s base prev parent ->chain_fmi s base rec ev.


Lemma chain_fmi_keep {F}(s t:state 64 F) base rec ev:chain_fmi s base rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->chain_fmi t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev m56 B R G1 G2 Rp P V M Fm Tail IH];intros Keep;[constructor|].
destruct(frame_record_room ev R)as(Hi & _);destruct(frame_record_room parent Rp)as(Hp & _).
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->gas_cell t rec k=gas_cell s rec k).
{ intros k Kk;unfold gas_cell;apply Keep;unfold marked_cells,stack_cells;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
assert(Par:forall k,k<=40 ->gas_cell t parent k=gas_cell s parent k).
{ intros k Kk;unfold gas_cell;apply Keep;left;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia. }
apply(fmi_link t base rec ev parent prev m56 B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- destruct Fm as(mem & len & cap & M24 & M32 & M40 & L1 & L2);exists mem,len,cap;rewrite !Par by lia;repeat split;assumption.
- apply IH;intros a A;apply Keep;left;right.
destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in *;lia.
Qed.
(* At a pop (rec<>base) the link supplies the parent's frame-memory invariant against the saved mark. *)
Lemma chain_fmi_pop {F}(s:state 64 F) base rec ev parent prev m56:chain_fmi s base rec ev ->rec<>base ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 56=panSem.Word m56 ->
frame_fmi s parent m56 /\chain_fmi s base prev parent.
Proof.
intros Ch Nb P V M;destruct Ch as[|rec ev parent' prev' m56' _ _ _ _ _ P' V' M' Fm Tail];[congruence|].
rewrite P in P';rewrite V in V';rewrite M in M';injection P' as <-;injection V' as <-;injection M' as <-;exact(conj Fm Tail).
Qed.
(* At a push the parent's invariant against the current frame_mem_ptr, saved as the new record's m56,
   extends the chain. *)
End Qzfa1.

Module Qzfa2.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz17 Qz46 Qzdb Qz337 Qze5 Qz150 Qz2b2 Qz940 Qz2b7 Qz941.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzeea Qzfa1.
(* Push and pop transfers of the frame-memory invariant along the frame stack. top_fmi is the running
   frame's invariant against the current arena pointers; chain_fmi (ChainFmi) carries each suspended
   parent's invariant against the child_mem_mark saved in its child's record. The memory premises are
   exactly the cells that must survive start_child / finish_child. *)
Definition top_fmi {F}(s:state 64 F)(ev:word 64):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
frame_fmi s ev fp /\w2n fp<=w2n sp.
Definition field_cell(ev a:word 64):=a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w.
Lemma frame_fmi_keep {F}(s t:state 64 F) ev fp fp':frame_fmi s ev fp ->(forall a,field_cell ev a ->memory t a=memory s a) ->
w2n fp<=w2n fp' ->frame_fmi t ev fp'.
Proof.
intros(mem & len & cap & M24 & M32 & M40 & L1 & L2)Keep Le;exists mem,len,cap;unfold gas_cell in *.
rewrite !Keep by(unfold field_cell;tauto);repeat split;try assumption;lia.
Qed.
(* A step that keeps the running frame's fields, does not lower frame_mem_ptr and keeps it below
   scratch_ptr keeps top_fmi (allocation-only steps, scratch pushes within scratch_order). *)


(* Pop (finish_child). The popped record rec links to (parent, prev) with saved marks m48 >= m56.
   If finish_child keeps the parent's field cells and the cells protected for (prev,parent), and leaves
   frame_mem_ptr = m56 and scratch_ptr = m48, the parent is the running frame with its invariant
   back and the rest of the chain intact. *)
Theorem pop_transfer {F}(s t:state 64 F) base rec ev parent prev kind m48 m56:
chain_fmi s base rec ev ->rec<>base ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
gas_cell s rec 48=panSem.Word m48 ->gas_cell s rec 56=panSem.Word m56 ->w2n m56<=w2n m48 ->
(forall a,field_cell parent a ->memory t a=memory s a) ->(forall a,marked_cells prev parent a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m48) ->
top_fmi t parent /\chain_fmi t base prev parent.
Proof.
intros Ch Nb P V _ _ M Ord KeepF KeepM Fp Sp.
destruct(chain_fmi_pop s base rec ev parent prev m56 Ch Nb P V M)as(Fm & Tail).
split;[exists m56,m48;repeat split;try assumption;exact(frame_fmi_keep s t parent m56 m56 Fm KeepF(N.le_refl _))|].
exact(chain_fmi_keep s t base prev parent Tail KeepM).
Qed.
(* Pop from marked_chain directly: the link's saved marks satisfy m56 <= m48. *)


(* Push (start_child after frame_new). Before: ev runs with top_fmi at frame_mem_ptr = fp, which becomes
   child_mem_mark. After: the new record crec links (ev, rec) with [crec+56] = fp, the child frame
   satisfies frame_new's invariant, and the old frame's fields and protected cells survive. *)


(* frame_new's output cells give the child's frame_fmi against any frame_mem_ptr >= entry+1024. *)
End Qzfa2.

Module Qzfa3.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4.
Import Parameters.
Import alignment.
(* frame_open on a marked stack: the new record carries the link to the old top, and the old
   marked chain survives because frame_open writes only below the scratch pointer. *)
Lemma marked_push {F}(s t:state 64 F) base oev ocont rec0 ev0 kind msg fp sp len gas bank ret:
mapped s ->marked_placement s base oev ocont rec0 ev0 ->has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n rec0 ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),ret=ValWord child /\w2n child+280<=w2n sp /\w2n rec+104<=w2n child /\frame_record child /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 0=panSem.Word ev0 /\gas_cell t rec 8=panSem.Word rec0 /\gas_cell t rec 16=panSem.Word kind /\
marked_chain t base rec0 ev0 /\gas_cell t base 0=panSem.Word oev /\gas_cell t base 8=panSem.Word ocont.
Proof.
intros M Placed K Msg Fp Sp Low Order Floor Place Room Len Fit Gas Bank Empty Run.
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
pose proof(marked_framed s base rec0 ev0 Chain)as Fc.
destruct(framed_top s base rec0 ev0 Fc)as(B0 & R0);destruct(frame_record_room ev0 R0)as(Hi0 & _).
destruct(frame_open_push_effect s t ev0 rec0 kind msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order ltac:(lia)
Place Room Len Fit Gas Bank Empty Run)as(child & rec & -> & Record & Gap & Below & Evt & Rt & L0 & L8 & L16 & Keep).
assert(Kept:forall a,marked_cells rec0 ev0 a ->memory t a=memory s a)by(intros a C;apply Keep;unfold marked_cells,stack_cells in C;lia).
assert(Base:forall k,k<=16 ->gas_cell t base k=gas_cell s base k).
{ intros k Kk;unfold gas_cell;apply Keep;destruct(framed_base_above s base rec0 ev0 Fc)as[<-|Far].
- rewrite(cell_offset rec0 ev0 k R0 B0 ltac:(lia));lia.
- rewrite(base_offset s base rec0 ev0 k Fc ltac:(lia));lia. }
exists child,rec;refine(conj eq_refl (conj Gap (conj Below (conj Record (conj Evt (conj Rt (conj L0 (conj L8 (conj L16 (conj _ (conj _ _))))))))))).
- exact(marked_keep s t base rec0 ev0 Chain Kept).
- rewrite Base by lia;exact O0.
- rewrite Base by lia;exact O8.
Qed.
Example frame_start_fragment:
frame_neutral(function_body guestFn_frame_start)=true /\decls_good size_good(function_body guestFn_frame_start)=true /\
excludes_site mark_store neutral(function_body guestFn_frame_start)=true /\excludes_site mark_store neutral child_prelude=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz4b7.
(* The prelude keeps frame_mem_ptr: none of its callees allocates or releases frame memory. *)
Definition fp_writers:list funname:=map strlit["frame_mem_alloc";"frame_mem_release";"mem_init"].
Definition fp_tainted:list funname:=map strlit
["mem_init"; "frame_mem_alloc"; "frame_mem_release"; "extend_memory"; "charge_with_memory"; "frame_new";
"op_keccak"; "op_mstore"; "op_mstore8"; "op_mload"; "op_mcopy"; "op_log"; "copy_from_buffer";
"op_calldatacopy"; "op_codecopy"; "op_extcodecopy"; "op_returndatacopy"; "op_return"; "op_revert";
"op_dispatch"; "frame_open"; "finish_child"; "run_frames"; "start_child"; "process_message";
"process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call";
"op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition fp_allow(f:funname):bool:=neutral f && negb(existsb(fun g=>bool_decide(g=f))fp_tainted).
Example fp_closed:List.forallb(Qz2f5.entry_ok(strlit "frame_mem_ptr")fp_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_fp:keeps_key(strlit "frame_mem_ptr")fp_allow child_prelude=true.
Proof. vm_compute;reflexivity. Qed.
(* start_child on the marked stack. The marks it stores at +48/+56 are the parent's arena marks
   child_mark and child_mem_mark, bounded by the parent's record. *)
Import Qzeed Qzeee.
(* Fragment-local residuals: a residual of the whole root gives one for each reached fragment. *)


Example frame_start_sp:excludes_site sp_unsafe neutral(function_body guestFn_frame_start)=true /\check_live false(function_body guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma frame_start_direct:directly_safe(function_body guestFn_frame_start).
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Theorem marked_start_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) msg kind ret base oev ocont rec0 ev0 m48 m56:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->
mapped s ->has_word s(strlit "cm")msg ->has_word s(strlit "kind")kind ->kind<>n2w 0 ->empty_word s ->
scalar_locals s resume_args ->has_word s(strlit "child_mark")m48 ->has_word s(strlit "child_mem_mark")m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->
w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),w2n child+280<=w2n rec0 /\marked_placement t base oev ocont rec child /\scratch_order(w2n rec)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map) as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & Fa & Da & Xa & La).
destruct frame_start_fragment as(Fs & Ds & Xs & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);destruct(reached_global_shape root start p w _ _ P Gx)as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & endst & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set (s0:=st) in Body end.
destruct(seq_return_after child_prelude _ s0 endst ret
(fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body) as(u & Prefix & Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::resume_args) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn [resume_args List.map List.In] in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with |-context[FLOOKUP(locals u)?key]=>rewrite(framed_sound key child_prelude eq_refl _ _ _ Prefix Logic.I) end;
unfold s0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:has_word u(strlit "cm")msg /\has_word u(strlit "kind")kind).
{ split;unfold has_word;rewrite Keep_u by(cbn;auto);assumption. }
destruct(after_raise_guard _ _ _ _ _ _ _ Guard) as(G & Skip).
assert(Rs0:reached root start(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(function_body guestFn_start_child)s(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Skip.
destruct(call_then_return _ _ _ _ _ _ Skip) as(args & pc & ls & sh & value & opened & A & L & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call) as Normal.
assert(Ru:exists q,reached root start(Seq q after_open)u /\reached(function_body guestFn_start_child)s(Seq q after_open)u /\Rr(Seq q after_open)u /\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo & Ru & RuL & RuR & Nq).
assert(Rentry:reached root start after_open(set_locals(locals u)opened))
by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr after_open(set_locals(locals u)opened))
by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn [eval extra.OPT_MMAP] in A;rewrite(proj1 U),(proj2 U) in A;injection A as <-.
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st) in Call end.
(* prelude *)
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:scratch_order(w2n rec0)(globals s0))by(unfold s0;cbn [set_locals globals];exact Order).
assert(C1:code s0=guest_table)by(unfold s0;cbn [set_locals code];exact C).
destruct(marked_prog_placement child_prelude s0 s0 u child_prelude None base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0
(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))O0)Prefix)as(Pu & _).
pose proof(cap_run child_prelude s0 u(w2n rec0)None C1 Xp Lp prelude_direct O0 Prefix I)as Su.
(* frame_open *)
assert(Om0:scratch_order(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn [set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(cap_run child_prelude s0 u(w2n msg)None C1 Xp Lp prelude_direct Om0 Prefix I)as(fp & sp & Fpu & Spu & Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))
by exact(run_keeps_key(strlit "frame_mem_ptr")fp_allow fp_closed(child_prelude,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn [set_var set_locals globals] in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(gas_cell u msg 120)as[len]eqn:Len;destruct(gas_cell u msg 40)as[gas]eqn:Gas;destruct(gas_cell u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' & sp' & Fg & Sg & O');rewrite Fpu in Fg;injection Fg as <-;rewrite Spu in Sg;injection Sg as <-.
assert(K:has_word frame(strlit "kind")kind /\has_word frame(strlit "msg")msg) by(split;unfold has_word;change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) || change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU & _).
pose proof(returned_frame_open_length frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:empty_word frame).
{ destruct Ew as(w & Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(run_keeps_key(strlit "evm_empty")empty_allow empty_closed(child_prelude,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(marked_push frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(placement_same_marked u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)
Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)
as(child & rec & -> & Gap & Below & Record & Evt & Rt & N0 & N8 & N16 & Tail & B0 & B8).
destruct(frame_open_record_order frame opened _ (proj1 Mu) Call)as(_ & (rec' & Rc & So)).
rewrite Rt in Rc;injection Rc as <-.
(* resume stores and frame_start *)
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=guest_table).
{ change(code opened=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:scalar_locals entry(strlit "csnap"::resume_args)).
{ intros k[<-|In].
- pose proof(shape_checked_sound (strlit "csnap") child_prelude eq_refl s0 u None Prefix Logic.I) as Shape.
unfold slot_shape,s0 in Shape;cbn [set_var set_locals locals] in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map (@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One) in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap")) as[[[w]|fs|ty fs]|] eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w & W);exists w;unfold has_word;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)
as(entry2 & final & out & At2r & Me2 & Ge2 & F48 & F56 & F0 & Upper & Body2 & End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,marked_cells rec0 ev0 a \/w2n rec0<=w2n a ->~Qzeed.resume_record_cells rec a).
{ intros a Where(off & Off & ->).
unfold marked_cells,stack_cells in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(framed_top opened base rec0 ev0(marked_framed opened base rec0 ev0 Tail))as(Bt & _).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(marked_keep opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(marked_framed opened base rec0 ev0 Tail)as Fc.
rewrite(base_offset opened base rec0 ev0 k Fc ltac:(lia));destruct(framed_base_above opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(framed_top opened base rec0 ev0 Fc);lia. }
assert(P2:marked_placement entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+ rewrite F0 by auto;exact N0.
+ rewrite F0 by auto;exact N8.
+ rewrite F0 by auto;exact N16.
+ exact Nz.
+ apply F48;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+ apply F56;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+ exact L1.
+ exact L2.
+ exact L3.
+ lia.
+ exact Tail2.
- split;unfold gas_cell;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF & LvF).
destruct(marked_prog_placement(function_body guestFn_frame_start)entry2 entry2 final(function_body guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(reached_checked root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2
(ResF _ entry2 rec At2r Fs XsF LvF frame_start_direct ltac:(rewrite Ge2;exact Rt) ltac:(rewrite Ge2;exact So))Body2)as(Pf & _).
pose proof(cap_run after_open entry endst(w2n rec)_ Ce Xa La after_open_direct So Rest I)as Send.
injection End2 as Mend Gend.
exists child,rec;split;[lia|split;[|exact Send]].
exact(placement_same_marked endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl
(placement_same_marked final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End Qzfa3.

Module Qzfa4.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c.
Import Parameters.
Import alignment.
Lemma returned_decl_shape {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma has_word_other {F}(s:state 64 F) x v k w:has_word s k w ->x<>k ->has_word(set_var x v s)k w.
Proof. unfold has_word;cbn [set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma has_word_here {F}(s:state 64 F) x w:has_word(set_var x(ValWord w)s)x w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma frame_release_lookup:FLOOKUP guest_table(strlit "frame_mem_release")=
Some([(strlit "m",One)],(function_body guestFn_frame_mem_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma frame_release_result {F} pc ls rt(s t:state 64 F) m v:
lookup_code guest_table(strlit "frame_mem_release")[ValWord m]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s |+ (strlit "frame_mem_ptr",ValWord m) /\memory t=memory s.
Proof.
unfold lookup_code;rewrite frame_release_lookup;destruct(_ && _)%bool;[intros[= <- <- <-]E|discriminate].
unfold function_body in E;cbn [guestFn_frame_mem_release body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn [evaluate_body] in E.
match type of E with context[eval ?entry ?ex]=>assert(V:eval entry ex=Some(ValWord m))by(change(FLOOKUP(FEMPTY |+ (strlit "m",ValWord m))(strlit "m")=Some(ValWord m));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_);[injection E as <- <-;auto|discriminate E].
Qed.
Fixpoint strip_decs(n:nat)(p:prog 64):prog 64:=match n,p with S n,Dec _ _ _ b=>strip_decs n b | _,_=>p end.
Definition finish_core:=strip_decs 11(function_body guestFn_finish_child).
Definition fin_pre:=match finish_core with Seq a _=>a | _=>panLang.Skip end.
Definition fin_post:=match finish_core with Seq _(Seq _(Seq _(Seq d _)))=>d | _=>panLang.Skip end.
Definition fin_tail:=match finish_core with Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ g)))))=>g | _=>panLang.Skip end.
Definition ld(k:N):exp 64:=panLang.Load One(increment(strlit "rec")(n2w k)).
Example finish_body_shape:function_body guestFn_finish_child=
Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev"))
(Dec(strlit "parent")One(ld 0)(Dec(strlit "kind")One(ld 16)(Dec(strlit "msg")One(ld 40)
(Dec(strlit "new_account_charged")One(ld 64)(Dec(strlit "child_mark")One(ld 48)(Dec(strlit "child_mem_mark")One(ld 56)
(Dec(strlit "out_start")One(ld 72)(Dec(strlit "out_size")One(ld 80)(Dec(strlit "contract_address")One(ld 88)
(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))))))))))))))).
Proof. vm_compute;reflexivity. Qed.
Example finish_fragments:
frame_neutral fin_pre=true /\decls_good size_good fin_pre=true /\excludes_site mark_store neutral fin_pre=true /\
no_return fin_pre=true /\keeps_local(strlit "rec")fin_pre=true /\keeps_local(strlit "parent")fin_pre=true /\
keeps_local(strlit "child_mark")fin_pre=true /\keeps_local(strlit "child_mem_mark")fin_pre=true /\
frame_neutral fin_post=true /\decls_good size_good fin_post=true /\excludes_site mark_store neutral fin_post=true /\
no_return fin_post=true /\keeps_local(strlit "child_mark")fin_post=true /\keeps_local(strlit "child_mem_mark")fin_post=true /\
frame_neutral fin_tail=true /\decls_good size_good fin_tail=true /\excludes_site mark_store neutral fin_tail=true /\
fin_tail=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.
Ltac hw:=repeat first[exact(has_word_here _ _ _)|(apply has_word_other;[|discriminate])].
Lemma record_load {F}(w:state 64 F) rec k v c:has_word w(strlit "rec")rec ->eval w(ld k)=Some v ->gas_cell w rec k=panSem.Word c ->v=ValWord c.
Proof.
intros H E G;destruct(load_scalar_word _ _ _ _(increment_eval _ _ _(n2w k)H)E)as(x & -> & M).
change(gas_cell w rec k=panSem.Word x)in M;rewrite G in M;injection M as ->;reflexivity.
Qed.
(* finish_child pops the current child back to its parent and restores the parent's arena marks:
   scratch_release(child_mark) sets sp := m48 and frame_mem_release(child_mem_mark) sets
   fp := m56, the marks saved at +48/+56 of the popped record, so fp <= sp <= prev holds again. *)


Import Qzeed Qzee9 Qz440 Qz444.
Example finish_sp:excludes_site sp_unsafe neutral fin_pre=true /\check_live false fin_pre=true /\
excludes_site sp_unsafe neutral fin_post=true /\check_live false fin_post=true /\
excludes_site sp_unsafe neutral fin_tail=true /\check_live false fin_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fin_pre_direct:directly_safe fin_pre.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma fin_post_direct:directly_safe fin_post.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma fin_tail_direct:directly_safe fin_tail.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(returned_decl_shape _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) base oev ocont rec ev ret:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->rec<>base ->scratch_order(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists prev parent,marked_placement t base oev ocont prev parent /\scratch_order(w2n prev)(globals t) /\w2n ev+280<=w2n prev.
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);pose proof(reached_global_shape root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(record_load st rec0 48 v7 m48 ltac:(hw) V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(record_load st rec0 56 v8 m56 ltac:(hw) V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,marked_placement u11 base oev ocont prev parent /\scratch_order(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev).
{ destruct Final as(pr & pa & Pl & Ord & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:has_word w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:has_word w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(fin_pre,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_pre,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(finish_pop_ev,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_ev,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(finish_pop_cont,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_cont,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(fin_post,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_post,a)Nq _ _ Bad x eq_refl)).
(* the pre-pop block *)
pose proof(seq_return_after fin_pre _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw
(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1 & Keep1).
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:has_word y1(strlit "child_mark")m48)by(unfold has_word;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:has_word y1(strlit "child_mem_mark")m56)by(unfold has_word;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:gas_cell y1 rec0 48=panSem.Word m48)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:gas_cell y1 rec0 56=panSem.Word m56)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
(* the pop *)
pose proof(seq_return_after finish_pop_ev _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(seq_return_after finish_pop_cont _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
destruct(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)
as(prev' & m48' & m56' & P3 & Gap' & G48' & G56' & L1' & L2' & L3' & Mem3).
rewrite G48 in G48';injection G48' as <-;rewrite G56 in G56';injection G56' as <-.
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(global_assign_effect _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(global_assign_effect _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:scratch_order(w2n prev')(globals y3)).
{ destruct(cap_run fin_pre w y1(w2n rec0)None Cw SXp SLp fin_pre_direct ZOw A1 I)as(zfp & zsp & ZF1 & ZS1 & ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
(* the post-pop block *)
pose proof(seq_return_after fin_post _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_post y3 y3 y4 fin_post None base oev ocont prev' parent(path_code _ _ C0 _ _ Rpost)(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3
(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4 & _).
assert(Hcm4:has_word y4(strlit "child_mark")m48).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Km' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:has_word y4(strlit "child_mem_mark")m56).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Kmm' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(path_code _ _ C0 _ _ Ry4)as Cy4.
(* scratch_release(child_mark): sp := m48 *)
pose proof E15 as E15'.
pose proof(call_then_return _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn [extra.OPT_MMAP eval] in Ar1;unfold has_word in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(release_result pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)y5)
by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(path_code _ _ C0 _ _ Ry5)as Cy5.
(* frame_mem_release(child_mem_mark): fp := m56 *)
pose proof E16 as E16'.
pose proof(call_then_return _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn [extra.OPT_MMAP eval] in Ar2;rewrite Y5 in Ar2;cbn [set_locals locals] in Ar2;unfold has_word in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(frame_release_result pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start fin_tail y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr fin_tail y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:scratch_order(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:marked_placement y6 base oev ocont prev' parent).
{ apply(marked_placement_keep y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn [set_locals memory];rewrite Mz2,Y5;cbn [set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
(* pc_add and the return *)
pose proof(marked_prog_placement fin_tail y6 y6 _ fin_tail _ base oev ocont prev' parent(path_code _ _ C0 _ _ Ry6)(reached_checked root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6
(ResF fin_tail y6 prev' RrY6 Ft SXt SLt fin_tail_direct(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend & _).
rewrite Tail in E17.
pose proof(call_then_return _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
pose proof(path_code _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn [extra.OPT_MMAP eval] in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(routine_keeps_global_sound _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn [evaluate_body eval] in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
exists prev',parent;split;[|split;[|exact Gap']].
- refine(placement_same_marked _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn [globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
Qed.
End Qzfa4.

Module RunInv.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz19e Qz2b8 Qz431.
Import Qzef4 Qz31f.
Open Scope N_scope.
(* A generic invariant along evaluation: a state predicate P that depends only on memory and globals
   is preserved by a run of p from a state reached outside family W, provided every leaf statement
   preserves it (a local contract at the reached node) and every call into W preserves it from the
   callee entry to the callee's final state (a family summary). Composite statements and non-family
   calls are handled by the induction. *)
Definition is_leaf(p:prog 64):bool:=match p with Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|panLang.Call _ _ _|DecCall _ _ _ _ _=>false|_=>true end.
Section RunInv.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->P t.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->calls_here p f args ->
entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->P z.






End RunInv.
End RunInv.

Module Qzfa6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
(* The expansion caller bound at the shared charge_with_memory path and op_mcopy: every reached
   extend_memory entry has expand_by < 2^38 (the quote from extend_memory_cost1 or _cost2). *)
Definition cm_roots:=[strlit "charge_with_memory";strlit "op_mcopy";strlit "copy_from_buffer";strlit "op_call";strlit "op_callcode";strlit "op_create";strlit "op_create2";strlit "op_delegatecall";strlit "op_extcodecopy";strlit "op_keccak";strlit "op_log";strlit "op_return";strlit "op_returndatacopy";strlit "op_revert";strlit "op_staticcall"].
Definition cm_helpers:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory")))
(grow_preparation 15 (List.flat_map(fun f=>match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end)cm_roots)).
Definition cm_helper:=member_name cm_helpers.
Lemma cm_helpers_closed:forallb(excluded_entry expansion_mark cm_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint quote_path2(active:bool)(p:prog 64):bool:=
if excludes_site expansion_mark cm_helper p then true else negb(expansion_mark p) &&
match p with
|Seq a b=>framed quote_key a && quote_path2 active a && quote_path2 active b
|If _ a b=>quote_path2 active a &&quote_path2 active b
|Dec k _ _ b=>negb(bool_decide(k=quote_key)) &&quote_path2 active b
|DecCall k _ f _ b=>cm_helper f &&
(if bool_decide(k=quote_key) then (bool_decide(f=strlit "extend_memory_cost2")||bool_decide(f=strlit "extend_memory_cost1")) &&quote_path2 true b else quote_path2 active b)
|panLang.Call(Some(None,None)) f [RField i(Var Local k)]=>active &&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=quote_key)
|_=>false end.
Example cm_quote_sites:forallb(fun f=>match FLOOKUP guest_table f with Some(_,(b,_))=>quote_path2 false b|None=>false end)cm_roots=true.
Proof. vm_compute;reflexivity. Qed.
Lemma quote_bind_track1 {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz7e.entry_call s(strlit "extend_memory_cost1")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_quote true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(quote_one_size (set_locals ls(dec_clock s)) u _ C Run)as(f & d & -> & Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
Qed.


Theorem quote_path2_sound {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),
code s=guest_table ->tracks_quote active s ->reached p s expand_body t ->bounded_request t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path2]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site expansion_mark cm_helper p)eqn:Free end;
try solve[exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ C Free At)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(q & u & Step & More)];
try solve[subst;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence];
assert(Cu:code u=guest_table)by exact(child_code _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply distinct_operand in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L] R];inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu| |exact More]. apply(track_from_lookup active start0);[eapply framed_sound;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn] Id] K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(projected_request start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ cm_helpers_closed _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ Cu Clean More)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate.
+ destruct(bool_decide(_=quote_key))eqn:Key in Rest.
* apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply quote_bind_track|eapply quote_bind_track1];eassumption.
* eapply IHp;[exact Rest|exact Cu| |exact More]. apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
(* Every direct extend_memory caller: its expand_by is an extend_memory_cost1/_cost2 quote. *)
Corollary cm_request_bound {F} f ps b sh(s t:state 64 F):In f cm_roots ->FLOOKUP guest_table f=Some(ps,(b,sh)) ->code s=guest_table ->
reached b s expand_body t ->bounded_request t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(quote_path2_sound _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
(* With the frame-memory invariant (len <= cap, mem+cap <= frame_mem_ptr <= scratch_ptr <= scratchEnd) the
   bounded request gives em_run_fmi's caller bound len+expand_by < 2^40. *)
Lemma fmi_caller_bound(mem len cap fp sp d:word 64):w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
w2n len<=w2n cap ->w2n d<274877906944 ->w2n len+w2n d<1099511627776 /\w2n cap<1099511627776.
Proof. intros;change scratchEnd with 2965299200 in *;lia. Qed.
End Qzfa6.

Module Qzfa7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Definition rounding_decision:prog 64:=match function_body guestFn_extend_memory_cost1 with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))))))))=>p
|_=>panLang.Skip end.
Lemma rounded_expansion_extent {F}(s t:state 64 F) before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word -> w2n after<=w2n before+w2n delta.
Proof.
intros C B A Run Fin.
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(if w2n before <? w2n after then n2w 0 else n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(_ <? _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail;destruct(N.ltb_spec(w2n before)(w2n after))as[L|L];[|lia].
quote_bind Tail C Args Look Child Next.
lazymatch type of Tail with evaluate(_,?st)=_=>let H:=fresh in assert(H:code st=guest_table)by assumption;quote_bind Tail H Args2 Look2 Child2 Next2 end.
destruct(split_quote_guard _ _ _ _ _ _ Tail)as[Max|(_ & Last)].
{ injection Max as <- <-;contradiction. }
apply returned_expression in Last.
assert(Keep:has_word mid0(strlit "after")after /\has_word mid0(strlit "before")before).
{ unfold mid0,mid,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keep as[Af Be].
lazymatch type of Last with eval _ (panLang.RStruct[?cost;_])=_=>remember cost as fe in Last;cbn[eval extra.OPT_MMAP]in Last;
rewrite Af,Be in Last;destruct(eval mid0 fe)as[costval|]in Last;[|discriminate Last] end.
injection Last as _ Eq;subst delta;rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qzfa7.

Module Qzfa8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qz58 Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Lemma nonsaturated_add_extent {F}(s t:state 64 F)x y out:
has_word s(strlit "a")x ->has_word s(strlit "b")y ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out<>ValWord gas_ceiling_word ->
exists sum,out=ValWord sum /\w2n sum=w2n x+w2n y.
Proof.
intros X Y E Fin;destruct (returned_decl _ _ _ _ _ _ _ E) as (sum & u & Val & Run & _).
destruct (addition_inputs _ _ _ _ Val) as (a & b & V & U & ->).
change (FLOOKUP (locals s) (strlit "a")=Some(ValWord a)) in V;rewrite X in V;injection V as <-.
change (FLOOKUP(locals s)(strlit "b")=Some(ValWord b))in U;rewrite Y in U;injection U as <-.
set (st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert (A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (G:eval st (Cmp Lower (Var Local (strlit "s")) (Var Local (strlit "a")))=
Some(ValWord(if w2n (x+y)%w <? w2n x then n2w 1 else n2w 0))) by
(cbn [eval];rewrite S,A;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as branch;destruct (N.ltb_spec (w2n(x+y)%w) (w2n x)).
- change (Some(ValWord(n2w 18446744073709551615))=Some out) in branch;injection branch as <-.
contradiction.
- change (evaluate(panLang.Return (Var Local (strlit "s")),st)=(Some(panSem.Return out),u)) in branch.
apply returned_expression in branch;change (FLOOKUP (locals st) (strlit "s")=Some out) in branch;rewrite S in branch;injection branch as <-;exists(x+y)%w;split;[reflexivity|].
unfold word_add in *;rewrite w2n_n2w in *;pose proof(w2n_lt x)as Xb;pose proof(w2n_lt y)as Yb.
destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Over];[now apply N.mod_small|].
assert(W:(w2n x+w2n y)mod dimword 64=w2n x+w2n y-dimword 64).
{ replace(w2n x+w2n y)with((w2n x+w2n y-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by lia;apply N.mod_small;lia. }
lia.
Qed.
End Qzfa8.

Module Qzfa9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7.
Import Qzfa8.
Lemma ceil32_result_multiple {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>gas_ceiling_word ->w2n z mod 32=0.
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia);exact Z.
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(nonsaturated_add_extent en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w & Eq & Exact)end.
injection Eq as <-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod (w2n x) 32 ltac:(discriminate))as Parts;fold r in Parts.
replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End Qzfa9.

Module Qzfaa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzfa9 Qzf9c.
Local Opaque guest_table evaluate.
Lemma called_ceil_multiple {F}(s mid:state 64 F)vs pc ls rt val:
code s=guest_table ->lookup_code(code s)(strlit "ceil32")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
forall z,val=ValWord z ->z<>gas_ceiling_word ->w2n z mod 32=0.
Proof.
intros C L Body z -> Fin.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool eqn:Test in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Test as[_ Types];apply bool_decide_spec in Types.
inversion Types as[|? arg ? rest Shape More];subst;inversion More;subst.
destruct arg as[[x]| |];try discriminate Shape.
lazymatch type of Body with evaluate(_,?en)=_=>exact(ceil32_result_multiple en mid x z C eq_refl Body Fin)end.
Qed.
Theorem aligned_single_expansion {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->exists fee delta:word 64,rv=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta mod 32=0.
Proof.
intros C Run;unfold function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=guest_table)by assumption;
let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval & curout & Read & Tail & _);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=guest_table)by assumption end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C1:code st=guest_table)by assumption end.
quote_bind Run C1 ArgsB LookB CallB TailB.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C2:code st=guest_table)by assumption end.
quote_bind Run C2 ArgsA LookA CallA TailA;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_ |- _=>destruct(words_not_lower_skipped st x y H)as(before & after & Bef & Aft & Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=guest_table)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memory_gas_cost")=Some([(strlit "size",One)],(function_body guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=guest_table)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord gas_ceiling_word)by(
intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;
match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);
pose proof(nonsaturated_memory_size en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply returned_expression in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _ (panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;
cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;
try (subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE) end.
injection Run as <-;exists f,(after-before)%w;split;[reflexivity|].
assert(Nonsat:forall w:word 64,w2n w<=w2n after ->w<>gas_ceiling_word).
{ intros w Wle ->;change(18446744073709551615<=w2n after)in Wle;lia. }
assert(BA:w2n before mod 32=0).
{ eapply(called_ceil_multiple _ _ _ _ _ _ _ C1 LookB CallB before);[|apply Nonsat;lia].
cbn[eval]in Bef;unfold mid4,mid3 in Bef;cbn[set_var set_locals locals]in Bef;rewrite !FLOOKUP_UPDATE in Bef;injection Bef as BeforeEq;exact BeforeEq. }
assert(AA:w2n after mod 32=0).
{ eapply(called_ceil_multiple _ _ _ _ _ _ _ C2 LookA CallA after);[|apply Nonsat;lia].
cbn[eval]in Aft;unfold mid4 in Aft;cbn[set_var set_locals locals]in Aft;rewrite FLOOKUP_UPDATE in Aft;injection Aft as AfterEq;exact AfterEq. }
rewrite word_sub_w2n by(apply WORD_LS;lia).
pose proof(N.div_mod (w2n before)32 ltac:(discriminate));pose proof(N.div_mod (w2n after)32 ltac:(discriminate)).
replace(w2n after-w2n before)with((w2n after/32-w2n before/32)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End Qzfaa.

Module Qzfab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2a0 Qz4c Qz4d.
Import Qzf9d Qzfaa.
(* Alignment of the quoted expansion: extend_memory_cost2's delta is the sum of two aligned cost1
   deltas (or one of them on an early return), so it is a multiple of 32. *)
Definition aligned_expansion (v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944 /\w2n delta mod 32=0.
Lemma bind_aligned_quote {F}(s t:state 64 F)k sh es p rv:
code s=guest_table ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),w2n d<137438953472 /\w2n d mod 32=0 /\code mid=guest_table /\locals mid=locals s |+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=guest_table)by exact C end.
destruct(quote_one_size _ _ _ Ce Body)as(f & d & -> & Bound).
destruct(aligned_single_expansion _ _ _ Ce Body)as(f' & d' & Eq & Ald);injection Eq as <- <-.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem aligned_two_expansion {F}(s t:state 64 F) rv:code s=guest_table ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->aligned_expansion rv.
Proof.
intros C Run;destruct(bind_aligned_quote _ _ _ _ _ _ _ C Run)as(a & x & m & u & X & AX & Cm & Lm & Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply split_quote_guard in Tail as[Early|(_ & Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as <-;exists a,x;split;[reflexivity|split;[lia|exact AX]]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved & q & Read & B & _).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(bind_aligned_quote _ _ _ _ _ _ _ Cv After)as(b & y & m2 & u2 & Y & AY & Cm2 & Lm2 & Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as Lv.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply split_quote_guard in Last as[Early|(_ & Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as <-;exists b,y;split;[reflexivity|split;[lia|exact AY]]. }
apply returned_expression in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0) in Last;injection Last as <-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
assert(W:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite W;split;[lia|rewrite N.Div0.add_mod,AX,AY;reflexivity].
Qed.
End Qzfab.

Module Qzfac.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import Qzfa6 Qzfab Qzfaa.
(* Alignment at reached quote paths: every extend_memory entry reached from one of the 15 direct
   callers has expand_by < 2^38 and a multiple of 32 (the quote from extend_memory_cost1/_cost2). *)
Definition tracks_aligned {F}(active:bool)(s:state 64 F):=active=true ->
exists fee d,FLOOKUP(locals s)quote_key=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944 /\w2n d mod 32=0.
Definition aligned_request {F}(s:state 64 F):=exists d,has_word s(strlit "expand_by")d /\w2n d<274877906944 /\w2n d mod 32=0.
Lemma aligned_lookup {F}active(s t:state 64 F):
FLOOKUP(locals t)quote_key=FLOOKUP(locals s)quote_key ->tracks_aligned active s ->tracks_aligned active t.
Proof. intros E H On;destruct(H On)as(f & d & Pair & Bound);exists f,d;rewrite E;exact(conj Pair Bound). Qed.
Lemma aligned_bind2 {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz7e.entry_call s(strlit "extend_memory_cost2")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_aligned true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(aligned_two_expansion(set_locals ls(dec_clock s))u _ C Run)as(f & d & -> & Bound & Al);exists f,d;
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Bound Al)].
Qed.
Lemma aligned_bind1 {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz7e.entry_call s(strlit "extend_memory_cost1")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_aligned true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(quote_one_size(set_locals ls(dec_clock s))u _ C Run)as(f & d & -> & Bound).
destruct(aligned_single_expansion(set_locals ls(dec_clock s))u _ C Run)as(f' & d' & Eq & Al);injection Eq as <- <-.
exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[lia|exact Al]].
Qed.
Lemma aligned_projected {F}(s t:state 64 F)b ls rt:code s=guest_table ->tracks_aligned true s ->
Qz7e.entry_call s(strlit "extend_memory")[quote_arg]b ls rt ->
reached b(set_locals ls(dec_clock s))expand_body t ->aligned_request t.
Proof.
intros C T (vs & Args & L & _) At;destruct(T eq_refl)as(f & d & P & Bound & Al).
cbn[quote_arg extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite <-(expansion_entry_unique en t C At)end;exists d;split;[reflexivity|exact(conj Bound Al)].
Qed.
Local Opaque expansion_mark excludes_site expand_body.
Theorem aligned_path_sound {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),
code s=guest_table ->tracks_aligned active s ->reached p s expand_body t ->aligned_request t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path2]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site expansion_mark cm_helper p)eqn:Free end;
try solve[exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ C Free At)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(q & u & Step & More)];
try solve[subst;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence];
assert(Cu:code u=guest_table)by exact(child_code _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply distinct_operand in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(aligned_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L] R];inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu| |exact More]. apply(aligned_lookup active start0);[eapply framed_sound;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn] Id] K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(aligned_projected start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ cm_helpers_closed _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ Cu Clean More)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate.
+ destruct(bool_decide(_=quote_key))eqn:Key in Rest.
* apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply aligned_bind2|eapply aligned_bind1];eassumption.
* eapply IHp;[exact Rest|exact Cu| |exact More]. apply(aligned_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
Corollary cm_aligned_request {F} f ps b sh(s t:state 64 F):In f cm_roots ->FLOOKUP guest_table f=Some(ps,(b,sh)) ->code s=guest_table ->
reached b s expand_body t ->aligned_request t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(aligned_path_sound _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
End Qzfac.

Module Qzfad.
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
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qz17 Qz46 Qzdb Qz337 Qze5 Qz150 Qz2b2 Qz940 Qz2b7 Qz941.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzeea.
Import Qzfa1 Qzfa2.
(* Memory-length alignment along the frame stack: [ev+32] mod 32 = 0 for the running frame and every
   suspended parent. Companion to chain_fmi (same link geometry), with keep/pop/push transfers taking
   the same memory premises as pop_transfer/push_transfer. *)
Definition len_aligned {F}(s:state 64 F)(ev:word 64):=exists len:word 64,gas_cell s ev 32=panSem.Word len /\w2n len mod 32=0.
Inductive chain_aligned {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| al_base ev:chain_aligned s base base ev
| al_link rec ev parent prev:w2n rec+104<=w2n ev ->frame_record ev ->w2n ev+280<=w2n prev ->
w2n prev+104<=w2n parent ->frame_record parent ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->
len_aligned s parent ->chain_aligned s base prev parent ->chain_aligned s base rec ev.
Lemma len_aligned_keep {F}(s t:state 64 F) ev:len_aligned s ev ->memory t(ev+n2w 32)%w=memory s(ev+n2w 32)%w ->len_aligned t ev.
Proof. intros(len & L & A)K;exists len;unfold gas_cell in *;rewrite K;exact(conj L A). Qed.
Lemma chain_aligned_keep {F}(s t:state 64 F) base rec ev:chain_aligned s base rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->chain_aligned t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev B R G1 G2 Rp P V La Tail IH];intros Keep;[constructor|].
destruct(frame_record_room ev R)as(Hi & _);destruct(frame_record_room parent Rp)as(Hp & _).
assert(Cell:forall k,k<=16 ->gas_cell t rec k=gas_cell s rec k).
{ intros k Kk;unfold gas_cell;apply Keep;unfold marked_cells,stack_cells;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(al_link t base rec ev parent prev B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- apply(len_aligned_keep s t parent La);apply Keep;left;right;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia.
- apply IH;intros a A;apply Keep;left;right;destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in *;lia.
Qed.




(* Frame opening: frame_new sets [child+32] = 0. *)
Lemma fresh_len_aligned {F}(t:state 64 F) child:gas_cell t child 32=panSem.Word(n2w 0) ->len_aligned t child.
Proof. intro Z;exists(n2w 0);split;[exact Z|reflexivity]. Qed.
(* Expansion: [ev+32] = len + x with len and x aligned and no wrap. *)
End Qzfad.

Module Qzfae.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Import Qz501 Qz503 Qz2b4 Qz150 Qz2b3 Qz6d1 Qzfa3 Qzf21 Qz941 Qze5 Qz46 Qz17 Qz2b2 Qz2b0 Qzd8a Qzedb Qz4a Qz4f1 Qz72 Qz356 Qz4ac Qz2f9 Qz5f Qz2aa.
(* stack_beside_rec: the live operand-stack block [base, base+32cap) of frame ev lies below cur_cont
   or above cur_cont+64 (so it misses rec's protected prefix). Proved at the constructor edge
   (frame_new/frame_open: rec+104 <= base) and the growth edges of stack_push (new block below
   scratch_ptr <= cur_cont). A companion to placed_stack, so existing callers are unchanged. *)
Definition stack_beside_rec {F}(s:state 64 F)(ev rec:word 64):=exists base cap,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 232=panSem.Word cap /\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+64<=w2n base).








(* Growth edges: the reallocated block is below the scratch pointer at entry, which is <= cur_cont. *)
End Qzfae.

Module Qzfaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7.
Lemma ceil32_aligned_result {F}(s t:state 64 F)x rv:
has_word s(strlit "v")x ->w2n x mod 32=0 ->
evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return rv),t) ->rv=ValWord x.
Proof.
intros X Al Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(word_and(n2w 31:word 64)word_T)with(n2w 31:word 64)in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;rewrite Al in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(G:eval st(Cmp Equal(Var Local(strlit "r"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1)))by reflexivity.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early;change(FLOOKUP(locals st)(strlit "v")=Some rv)in Early;congruence.
Qed.
Lemma bound_ceil_local {F}(s t:state 64 F) key x name q rv:
code s=guest_table ->has_word s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z (u last:state 64 F),code u=guest_table /\locals u=locals s |+ (key,ValWord z) /\w2n x<=w2n z /\
(w2n x mod 32=0 ->z=x) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(ceil32_lower en mid x out C eq_refl Body)as(z & -> & Le);
assert(Aligned:w2n x mod 32=0 ->z=x)by(intro Al;pose proof(ceil32_aligned_result en mid x (ValWord z) eq_refl Al Body)as H;injection H as Eq;exact Eq)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 7].
Qed.
Definition rounding_calls:=DecCall(strlit "before") One(strlit "ceil32")[Var Local(strlit "cur")]
(DecCall(strlit "after") One(strlit "ceil32")[Var Local(strlit "endp")]rounding_decision).
Theorem quoted_endpoint_extent {F}(s t:state 64 F)cur endpoint fee delta:
code s=guest_table ->has_word s(strlit "cur")cur ->has_word s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(rounding_calls,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Fin.
destruct(bound_ceil_local _ _ _ _ _ _ _ C Cur Run)as(before & u & last & Cu & Lu & _ & Same & Tail);specialize(Same Al);subst before.
assert(E:has_word u(strlit "endp")endpoint)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(bound_ceil_local _ _ _ _ _ _ _ Cu E Tail)as(after & v & z & Cv & Lv & Le & _ & Decision).
assert(B:has_word v(strlit "before")cur)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:has_word v(strlit "after")after)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
pose proof(rounded_expansion_extent v z cur after fee delta Cv B A Decision Fin);lia.
Qed.
End Qzfaf.

Module Qzfb0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Definition endpoint_pricing:prog 64:=match function_body guestFn_extend_memory_cost1 with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem priced_range_fits {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Fin.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(sat_lower entry mid off out eq_refl Body)as(endpoint & -> & Min).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ change(Some(panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Branch;injection Branch as <- <-;contradiction. }
assert(NZ:endpoint<>gas_ceiling_word)by(intro Eq;assert(B:bool_decide(endpoint=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
destruct(nonsaturated_add_extent entry mid off size (ValWord endpoint) eq_refl eq_refl Body ltac:(intros H;injection H as Eq;contradiction))as(sum & Eq & Exact);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(quoted_endpoint_extent v z cur endpoint fee delta (proj1 Mu) Cv Ev' Al More Fin);lia.
Qed.
End Qzfb0.

Module Qzfb1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qz11f Qz11e Qz51 Qze2.
Definition saturated_operand (a b c d:word 64):word 64:=
if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0) then a else gas_ceiling_word.
Lemma sat_word_result {F}(s t:state 64 F)a b c d out:
FLOOKUP(locals s)(strlit "v")=Some(call_value a b c d) ->
evaluate(function_body guestFn_sat_word,s)=(Some(panSem.Return out),t) ->out=ValWord(saturated_operand a b c d).
Proof.
intros V E;unfold saturated_operand.
lazymatch type of E with evaluate(?p,_)=_=>let q:=eval cbv[function_body guestFn_sat_word body]in p in
lazymatch q with Seq(If ?g _ _) _=>assert(G:eval s g=Some(ValWord(if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then n2w 0 else n2w 1))) end end.
{ cbn[eval extra.OPT_MMAP];rewrite !V;change(Some(ValWord(if negb(bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0))then (n2w 1:word 64) else n2w 0))=Some(ValWord(if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then n2w 0 else n2w 1)));destruct(bool_decide _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G E)as T;destruct(bool_decide _).
- change(evaluate(panLang.Return(RField 0(Var Local(strlit "v"))),s)=(Some(panSem.Return out),t))in T.
apply returned_expression in T;cbn[eval]in T;rewrite V in T;injection T as <-;reflexivity.
- injection T as <-;reflexivity.
Qed.
Lemma quote_quad_binding {F}(s t:state 64 F) key name fn formal body q (arg:v 64) answer rv:
mapped s ->FLOOKUP(locals s)name=Some arg ->
FLOOKUP guest_table fn=Some([(formal,quad_shape)],(body,One)) ->read_only(fun _=>false)body=true ->
(forall en mid:state 64 F,forall out,FLOOKUP(locals en)formal=Some arg ->evaluate(body,en)=(Some(panSem.Return out),mid) ->out=ValWord answer) ->
evaluate(DecCall key One fn[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists (u z:state 64 F),mapped u /\memory_globals u=memory_globals s /\locals u=locals s |+ (key,ValWord answer) /\evaluate(q,u)=(Some(panSem.Return rv),z).
Proof.
intros M Arg Lookup Pure Returns Run;pose proof(proj1 M)as C;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & z & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>assert(A:FLOOKUP(locals entry)formal=Some arg)by(cbn[set_locals locals];change(FLOOKUP(FEMPTY |+ (formal,arg))formal=Some arg);rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity);
pose proof(Returns entry mid out A Body)as ->;
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)body Pure entry mid _ C Body)as Data end.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,z end;split;[exact(mapped_preserved _ _ _ _ Body M)|auto 7].
Qed.
End Qzfb1.

Module Qzfb2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Lemma saturated_local {F}(s t:state 64 F) key name a b c d q rv:
mapped s ->FLOOKUP(locals s)name=Some(call_value a b c d) ->
evaluate(DecCall key One(strlit "sat_word")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists (u z:state 64 F),mapped u /\memory_globals u=memory_globals s /\
locals u=locals s |+ (key,ValWord(saturated_operand a b c d)) /\evaluate(q,u)=(Some(panSem.Return rv),z).
Proof.
intros M A;apply(quote_quad_binding s t key name (strlit "sat_word")(strlit "v")(function_body guestFn_sat_word)q (call_value a b c d) _ rv M A).
- vm_compute;reflexivity.
- reflexivity.
- intros en mid out;exact(sat_word_result en mid a b c d out).
Qed.
Theorem single_range_fits {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(priced_range_fits w final ev cur _ _ fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzfb2.

Module Qzfb3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz2d6 Qz197.
Definition memory_price_words w:=3*w+w*w/512.
Definition memory_paid_words budget:=N.sqrt(768*768+512*(budget+1)-1)-768.
Example block_memory_words_checked:memory_paid_words 200000000=319232.
Proof. vm_compute;reflexivity. Qed.
Lemma memory_price_inverse w budget:memory_price_words w<=budget ->w<=memory_paid_words budget.
Proof.
unfold memory_price_words,memory_paid_words;intro H.
pose proof(N.div_mod (w*w)512 ltac:(discriminate))as D;pose proof(N.mod_lt(w*w)512 ltac:(discriminate))as R.
assert(Sq:(w+768)*(w+768)<=768*768+512*(budget+1)-1)by nia.
apply N.sqrt_le_mono in Sq;rewrite N.sqrt_square in Sq;lia.
Qed.
Lemma memory_square_low (w:word 64):w2n w<4294967296 ->w2n(fst(square_parts w))=w2n w*w2n w.
Proof.
intro Small;assert(A:(w && n2w 4294967295)%w=w).
{ unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,N.mod_small,n2w_w2n;[reflexivity|exact Small]. }
assert(B:word_lsr w 32=n2w 0).
{ rewrite <-(n2w_w2n(word_lsr w 32)),w2n_lsr,N.div_small;[reflexivity|exact Small]. }
unfold square_parts;rewrite A,B, mul_zero_word.
assert(Z:(w*n2w 0)%w=n2w 0)by(unfold word_mul;rewrite N.mul_0_r;reflexivity).
rewrite Z;change (w2n(fst(word_add_carry(w*w)%w(n2w 0)(n2w 0)))=w2n w*w2n w).
unfold word_add_carry;cbn[fst];unfold word_mul;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by nia;reflexivity.
Qed.
Lemma memory_square_high_small (w:word 64):w2n w<4294967296 ->snd(square_parts w)=n2w 0.
Proof.
intro Small;assert(A:(w && n2w 4294967295)%w=w).
{ unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,N.mod_small,n2w_w2n;[reflexivity|exact Small]. }
assert(B:word_lsr w 32=n2w 0).
{ rewrite <-(n2w_w2n(word_lsr w 32)),w2n_lsr,N.div_small;[reflexivity|exact Small]. }
unfold square_parts;rewrite A,B, mul_zero_word.
assert(Z:(w*n2w 0)%w=n2w 0)by(unfold word_mul;rewrite N.mul_0_r;reflexivity).
rewrite Z;change((n2w 0+(n2w 0+(n2w 0+(snd(word_add_carry(w*w)%w(n2w 0)(n2w 0))+n2w 0))))%w=n2w 0).
assert(No:snd(word_add_carry(w*w)%w(n2w 0)(n2w 0))=n2w 0).
{ unfold word_add_carry;cbn[snd];change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r.
destruct(dimword 64<=?w2n(w*w)%w)eqn:Large;[apply N.leb_le in Large;pose proof(w2n_lt(w*w)%w);lia|reflexivity]. }
rewrite No;reflexivity.
Qed.
Import Qzfaf.
Lemma aligned_words_result {F}(s t:state 64 F)x out:
code s=guest_table ->has_word s(strlit "n")x ->w2n x mod 32=0 ->
evaluate(function_body guestFn_words_of,s)=(Some(panSem.Return out),t) ->out=ValWord(word_lsr x 5).
Proof.
intros C X Al Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & mid & z & Args & L & Call & Ret & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(ceil32_aligned_result en mid x val eq_refl Al Call)as -> end.
apply returned_expression in Ret;cbn[eval set_var set_locals locals]in Ret;rewrite FLOOKUP_UPDATE in Ret;injection Ret as <-;reflexivity.
Qed.
Theorem nonsaturated_memory_price {F}(s t:state 64 F)x fee:
code s=guest_table ->has_word s(strlit "size")x ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return (ValWord fee)),t) ->
(fee<>gas_ceiling_word \/ (w2n x mod 32=0 /\w2n x/32<4294967296)) ->exists n,w2n x<=32*n+31 /\w2n fee=memory_price_words n /\(w2n x mod 32=0 ->n=w2n x/32).
Proof.
intros C X Run Finite.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & Look & WRun & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "words_of")=Some([(strlit "n",One)],(function_body guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(words_length en z x val C eq_refl WRun)as(w & -> & Len & Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & pc & ls & rt & val & z2 & u2 & Args2 & Look2 & Mul & End & _).
assert(W:has_word mid(strlit "w")w)by(apply Qz159.bind_same).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as <-.
assert(Cm:code mid=guest_table)by(unfold mid;change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,mul64_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(square_guest en z2 w val ltac:(unfold has_word;cbn[locals set_locals];change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity) eq_refl Mul)as -> end.
lazymatch type of End with evaluate(Seq(If ?g _ _) _,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1))) end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(square_parts w)=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(square_parts w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(square_parts w)=n2w 0))eqn:High.
2:{ change(Some(ValWord gas_ceiling_word)=Some(ValWord fee))in Choice;injection Choice as <-;destruct Finite as[Bad|(Al & Small)];[contradiction|].
lazymatch type of WRun with evaluate(_,?en)=_=>pose proof(aligned_words_result en z x (ValWord w) C eq_refl Al WRun)as U;injection U as U end.
assert(HighZero:snd(square_parts w)=n2w 0)by(apply memory_square_high_small;rewrite U,w2n_lsr;exact Small).
assert(Yes:bool_decide(snd(square_parts w)=n2w 0)=true)by(now apply bool_decide_spec);congruence. }
apply bool_decide_spec in High;pose proof(square_high_bound _ Max High)as Small.
pose proof(memory_square_low _ Small)as Low.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Choice)as(vs & body & ls & sh & out & z3 & fin & AddArgs & L & Add & Ret & _).
assert(Wl:has_word last(strlit "w")w)by(unfold last,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Sq:FLOOKUP(locals last)(strlit "sq")=Some(panSem.RStruct[ValWord(fst(square_parts w));ValWord(snd(square_parts w))]))by(unfold last;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(left:=(w*n2w 3)%w);set(right:=word_lsr(fst(square_parts w))9).
assert(Args3:vs=[ValWord left;ValWord right]).
{ cbn[extra.OPT_MMAP eval]in AddArgs;rewrite Wl,Sq in AddArgs;injection AddArgs as <-;reflexivity. }
subst vs;assert(Cz:code last=guest_table)by(unfold last;change(code z2=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Mul);exact Cm).
assert(Fadd:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fadd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(A:w2n left=w2n w*3)by(unfold left,word_mul;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n w*w2n(n2w 3:word 64)<18446744073709551616);change(w2n(n2w 3:word 64))with 3;lia]).
assert(B:w2n right=(w2n w*w2n w)/512)by(unfold right;rewrite w2n_lsr,Low;reflexivity).
assert(Fit:w2n left+w2n right<dimword 64).
{ rewrite A,B;change(dimword 64)with 18446744073709551616;assert(Lim:w2n w*w2n w<=18446744065119617025)by nia.
pose proof(N.div_le_mono _ _ 512 ltac:(discriminate) Lim)as U;change(18446744065119617025/512)with 36028797002186752 in U;lia. }
lazymatch type of Add with evaluate(_,?en)=_=>pose proof(add_sat_no_overflow en z3 left right out ltac:(unfold has_word;cbn[set_locals locals];change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord left) |+ (strlit "b",ValWord right))(strlit "a")=Some(ValWord left));rewrite !FLOOKUP_UPDATE;reflexivity) eq_refl Fit Add)as -> end.
apply returned_expression in Ret;cbn [eval set_var set_locals locals]in Ret;rewrite FLOOKUP_UPDATE in Ret;injection Ret as <-.
exists(w2n w);split;[exact Len|split;[unfold word_add,memory_price_words;rewrite w2n_n2w,N.mod_small by exact Fit;lia|]].
intro Al;lazymatch type of WRun with evaluate(_,?en)=_=>pose proof(aligned_words_result en z x (ValWord w) C eq_refl Al WRun)as U;injection U as -> end;rewrite w2n_lsr;reflexivity.
Qed.
Corollary paid_memory_size {F}(s t:state 64 F)x fee budget:
code s=guest_table ->has_word s(strlit "size")x ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
w2n fee<=budget ->budget<18446744073709551615 ->w2n x<=32*memory_paid_words budget+31.
Proof.
intros C X Run Paid Cap;assert(Finite:fee<>gas_ceiling_word)by(intro Eq;subst fee;change(w2n gas_ceiling_word)with 18446744073709551615 in Paid;lia).
destruct(nonsaturated_memory_price s t x fee C X Run (or_introl Finite))as(n & Len & Fee & _);rewrite Fee in Paid;pose proof(memory_price_inverse n budget Paid);lia.
Qed.
Corollary paid_aligned_memory {F}(s t:state 64 F)x fee:
code s=guest_table ->has_word s(strlit "size")x ->w2n x mod 32=0 ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
w2n fee<=200000000 ->w2n x<=10215424.
Proof.
intros C X Al Run Paid;pose proof(paid_memory_size s t x fee 200000000 C X Run Paid ltac:(reflexivity))as H.
rewrite block_memory_words_checked in H;pose proof(N.div_mod(w2n x)32 ltac:(discriminate));lia.
Qed.
End Qzfb3.

Module Qzfb4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7 Qzfb3.
Lemma memory_cost_binding {F}(s t:state 64 F)key name x q rv:
code s=guest_table ->has_word s name x ->
evaluate(DecCall key One(strlit "memory_gas_cost")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists (en z:state 64 F) val (u last:state 64 F),code en=guest_table /\has_word en(strlit "size")x /\
evaluate(function_body guestFn_memory_gas_cost,en)=(Some(panSem.Return val),z) /\
code u=guest_table /\locals u=locals s |+ (key,val) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & endp & A & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in A;rewrite X in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "memory_gas_cost")=Some([(strlit "size",One)],(function_body guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>lazymatch type of Tail with evaluate(_,?u)=_=>exists en,z,val,u,endp end end.
repeat split;try assumption;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
Qed.
Theorem paid_growth_quote {F}(s t:state 64 F)before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
w2n before<w2n after ->evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->
exists (pre post pz sz:state 64 F) cb ca,code pre=guest_table /\code post=guest_table /\
has_word pre(strlit "size")before /\has_word post(strlit "size")after /\
evaluate(function_body guestFn_memory_gas_cost,pre)=(Some(panSem.Return(ValWord cb)),pz) /\
evaluate(function_body guestFn_memory_gas_cost,post)=(Some(panSem.Return(ValWord ca)),sz) /\
fee=(ca-cb)%w /\delta=(after-before)%w /\ca<>gas_ceiling_word /\
(w2n cb+w2n fee<=200000000 ->w2n after mod 32=0 ->w2n after<=10215424).
Proof.
intros C B A Grow Run Fin.
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(memory_cost_binding _ _ _ _ _ _ _ C A Tail)as(post & sz & cv & u & zz & Cpost & Apost & After & Cu & Lu & More).
assert(Bu:has_word u(strlit "before")before)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(memory_cost_binding _ _ _ _ _ _ _ Cu Bu More)as(pre & pz & bv & v & endp & Cpre & Bpre & Before & Cv & Lv & Guard).
destruct(split_quote_guard _ _ _ _ _ _ Guard)as[Bad|(NotMax & Last)];[injection Bad as <- <-;contradiction|].
apply returned_expression in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Lv,!FLOOKUP_UPDATE in Last;cbn in Last;rewrite Lu,!FLOOKUP_UPDATE in Last.
unfold has_word in A,B;rewrite A,B in Last.
destruct cv as[[ca]| |],bv as[[cb]| |];try discriminate Last.
injection Last as <- <-.
assert(Finite:ca<>gas_ceiling_word).
{ intro Eq;subst ca;cbn[eval]in NotMax;rewrite Lv,FLOOKUP_UPDATE in NotMax;cbn in NotMax;rewrite Lu,FLOOKUP_UPDATE in NotMax;discriminate. }
exists pre,post,pz,sz,cb,ca;repeat first[assumption|split;[reflexivity|]|split;[assumption|]].
intros Paid Al;apply(paid_aligned_memory post sz after ca Cpost Apost Al After).
destruct(N.le_gt_cases(w2n cb)(w2n ca))as[Le|Gt];[rewrite word_sub_w2n in Paid by(now apply WORD_LS);lia|lia].
Qed.
End Qzfb4.

Module Qzfb5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa7 Qzfb3.
Import Qzfb4.
Lemma memory_words_monotone x y:x<=y ->memory_price_words x<=memory_price_words y.
Proof. unfold memory_price_words;intro H;pose proof(N.div_le_mono (x*x)(y*y)512 ltac:(discriminate) (N.mul_le_mono _ _ _ _ H H));lia. Qed.
Definition memory_marginal (before fee delta:word 64):=
memory_price_words((w2n before+w2n delta)/32)=memory_price_words(w2n before/32)+w2n fee /\ w2n fee<72057594037927936.
Theorem rounded_memory_marginal {F}(s t:state 64 F)before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n before mod 32=0 ->w2n delta mod 32=0 ->fee<>gas_ceiling_word ->memory_marginal before fee delta.
Proof.
intros C B A Run Al Align Fin;unfold memory_marginal.
destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Covered].
- destruct(paid_growth_quote s t before after fee delta C B A Grow Run Fin)
as(pre & post & pz & sz & cb & ca & Cp & Cs & Bp & Asz & OldRun & NewRun & Fee & Delta & FinC & _).
assert(High:w2n after<137438953472)by(apply(nonsaturated_memory_size post sz after (ValWord ca) Cs Asz NewRun);intro E;injection E as Bad;contradiction).
assert(Small:w2n before/32<4294967296)by(pose proof(N.div_mod(w2n before)32 ltac:(discriminate));lia).
destruct(nonsaturated_memory_price pre pz before cb Cp Bp OldRun (or_intror(conj Al Small)))as(n & _ & Price & N);rewrite(N Al)in Price.
assert(Size:w2n before+w2n delta=w2n after)by(rewrite Delta,word_sub_w2n by(apply WORD_LS;lia);lia).
assert(Ali:w2n after mod 32=0)by(rewrite <-Size;rewrite N.add_mod by discriminate;rewrite Al,Align;reflexivity).
destruct(nonsaturated_memory_price post sz after ca Cs Asz NewRun (or_introl FinC))as(m & _ & Cost & W);rewrite(W Ali)in Cost.
assert(Le:w2n cb<=w2n ca)by(rewrite Price,Cost;apply memory_words_monotone,N.div_le_mono;lia).
assert(D:w2n fee=w2n ca-w2n cb)by(rewrite Fee,word_sub_w2n by(now apply WORD_LS);reflexivity).
rewrite Size;split;[lia|].
assert(H:w2n after/32<=4294967295)by(pose proof(N.div_mod(w2n after)32 ltac:(discriminate));lia).
pose proof(memory_words_monotone _ _ H)as Max;change(memory_price_words 4294967295)with 36028809887088637 in Max;lia.
- unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=false)by(now apply N.ltb_ge);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Early;injection Early as <- <-.
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;split;reflexivity.
Qed.
End Qzfb5.

Module Qzfb6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.

Import Qzfb4 Qzfb3 Qzfaf Qzfaa Qzfb2.
Import Qzfb5.
Lemma endpoint_memory_marginal {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->w2n delta mod 32=0 ->memory_marginal cur fee delta.
Proof.
intros M Fr Ev Len Al Off Size Run Fin Align.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(sat_lower entry mid off out eq_refl Body)as(endpoint & -> & Min).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ change(Some(panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Branch;injection Branch as <- <-;contradiction. }
assert(NZ:endpoint<>gas_ceiling_word)by(intro Eq;assert(B:bool_decide(endpoint=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
destruct(nonsaturated_add_extent entry mid off size (ValWord endpoint) eq_refl eq_refl Body ltac:(intros H;injection H as Eq;contradiction))as(sum & Eq & Exact);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
destruct(bound_ceil_local v _ _ _ _ _ _ (proj1 Mu) Cv More)as(before & v1 & z1 & C1 & Loc1 & _ & Same & Next);specialize(Same Al);subst before.
assert(Ep1:has_word v1(strlit "endp")endpoint)by(unfold has_word;rewrite Loc1,FLOOKUP_UPDATE;exact Ev').
destruct(bound_ceil_local _ _ _ _ _ _ _ C1 Ep1 Next)as(after & v2 & z2 & C2 & Loc2 & _ & _ & Decision).
assert(Bo:has_word v2(strlit "before")cur)by(unfold has_word;rewrite Loc2,FLOOKUP_UPDATE;cbn;rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
assert(Af:has_word v2(strlit "after")after)by(unfold has_word;rewrite Loc2,FLOOKUP_UPDATE;reflexivity).
exact(rounded_memory_marginal v2 z2 cur after fee delta C2 Bo Af Decision Al Align Fin).
Qed.
Theorem single_memory_marginal {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->memory_marginal cur fee delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(aligned_single_expansion s t _ (proj1 M) E)as(f & d' & [= <- <-] & Align).
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ rewrite Z in Size;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q zero_value (n2w 1)_ M Size ltac:(vm_compute;reflexivity) eq_refl zero_value_test E)as(u & z & _ & _ & L & Guard)end.
assert(Zu:has_word u(strlit "z")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Zu;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Early;injection Early as <- <-.
unfold memory_marginal;change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;split;reflexivity. }
unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(endpoint_memory_marginal w final ev cur (saturated_operand a b c d)(saturated_operand h i j k) fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzfb6.

Module Qzfb7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa Qz464.
Example single_quote_read_only:arithmetic_read_only (arithmetic_reader 5)(function_body guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qzfb6 Qzfb5 Qz106.
Lemma bound_marginal_quote {F}(s t:state 64 F) key sh es q rv:
mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472 /\w2n d mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
f<>gas_ceiling_word ->memory_marginal cur f d.
Proof.
intros M Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & d & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur Fr Ev Cell A Fin.
apply Bool.andb_true_iff in Well as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,quad_shape)=shape_of ?v |- _=>let x:=fresh in let y:=fresh in let z':=fresh in let w:=fresh in
destruct(shape_is_quad v(eq_sym H))as(x & y & z' & w & ->);clear H end.
eapply(single_memory_marginal entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
End Qzfb7.

Module Qzfb8.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz2f8.
Import list.
Import alist.
Import Qzee8 Qz4b Qz337 Qz7f Qz431 Qz48 Qz49 Qz2a8 Qz2f4 Qz976 Qz93f.
Import Qz7e Qz1a3 Qz31f Qz942 Qz2f5 Qzdb Qz3e Qz2b8 Qz1a2 Qz2f9 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Destination layout of extend_memory's memzero calls. With the frame-memory invariant at the
   call (the current frame's memory [mem,mem+cap) ends at or below frame_mem_ptr <= scratch_ptr,
   len <= cap) and no-overflow bounds, both memzero destinations end at or below scratch_ptr. *)
Section Reach.
Context {F:Type}.
Lemma rs_seq a b(s:state 64 F) p u:reached(Seq a b)s p u ->
(p=Seq a b /\u=s) \/reached a s p u \/exists s',evaluate(a,s)=(None,s') /\reached b s' p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;[left;exact R'|right;eexists;split;eassumption]. Qed.
Lemma rs_dec x sh e b(s:state 64 F) p u:reached(Dec x sh e b)s p u ->
(p=Dec x sh e b /\u=s) \/exists v,eval s e=Some v /\reached b(set_var x v s)p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma rs_if g a b(s:state 64 F) p u:reached(If g a b)s p u ->
(p=If g a b /\u=s) \/exists w,eval s g=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma rs_leaf q(s:state 64 F) p u:reached q s p u ->(forall q' u',~child_run q s q' u') ->p=q /\u=s.
Proof. intros R N;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q' & t & E & _)];[auto|destruct(N _ _ E)]. Qed.
Lemma rs_call d f args(s:state 64 F) p u:reached(panLang.Call(Some(d,None))f args)s p u ->
(p=panLang.Call(Some(d,None))f args /\u=s) \/exists body ls rt,Qz7e.entry_call s f args body ls rt /\reached body(set_locals ls(dec_clock s))p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;do 3 eexists;split;eassumption. Qed.
End Reach.
Lemma next_room(p n lim:word 64):w2n p<=w2n lim ->w2n n<=w2n(lim-p)%w ->w2n lim<4611686018427387904 ->
w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros P Narg Lim;rewrite word_sub_w2n in Narg by(apply WORD_LS;assumption).
unfold heap_next;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem frame_alloc_room {F}(s t:state 64 F) fp sp nv val:code s=guest_table ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
has_word s(strlit "n")nv ->w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n fp+w2n nv<=w2n q /\w2n q<=w2n sp /\globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\memory t=memory s.
Proof.
intros C Fp Sp Nv Ord Small E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Narg.
unfold has_word in Nv;rewrite Nv in Narg;injection Narg as <-.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Nv in Calc.
assert(Q:qv=ValWord(heap_next fp nv)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp nv) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as (_ & Mt & G);exists(heap_next fp nv);split;[exact(next_room fp nv sp Ord Enough Small)|split;[exact Cap|split;[cbn [globals set_locals];exact G|exact Mt]]].
Qed.
(* The shape of extend_memory. *)
Definition lv(k:string):exp 64:=Var Local(strlit k).
Definition em_grow_tail:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub [lv "ncap";lv "cap"]])
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add [panLang.Load One(gas_addr(strlit "ev")24);lv "cap"];Op asm.Sub [lv "ncap";lv "cap"]])
(panLang.Store(gas_addr(strlit "ev")40)(lv "ncap"))).
Definition em_grow:prog 64:=Dec(strlit "ncap")One(Panop Mul [lv "cap";panLang.Const(n2w 2)])
(Seq(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add [lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip)em_grow_tail).
Definition em_tail:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add [panLang.Load One(gas_addr(strlit "ev")24);lv "len"];lv "expand_by"])
(Seq(panLang.Store(gas_addr(strlit "ev")32)(lv "nlen"))(panLang.Return(panLang.Const(n2w 0)))).
Definition em_shape:prog 64:=Seq(If(Cmp asm.Equal(lv "expand_by")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)
(Dec(strlit "len")One(panLang.Load One(gas_addr(strlit "ev")32))(Dec(strlit "cap")One(panLang.Load One(gas_addr(strlit "ev")40))
(Dec(strlit "nlen")One(Op asm.Add [lv "len";lv "expand_by"])(Seq(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip)em_tail)))).
Definition mz_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memzero")|_=>false end.
Definition mz_allow(f:funname):bool:=bool_decide(f=strlit "frame_mem_alloc") || bool_decide(f=strlit "memzero") || bool_decide(f=strlit "trap_with").
Example mz_table:forallb(excluded_entry mz_call mz_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
(* No memzero call node is reached inside frame_mem_alloc or memzero. *)
Lemma mz_inside {F}(u:state 64 F) f args b ls rt q w a:code u=guest_table ->Qz7e.entry_call u f args b ls rt ->mz_allow f=true ->
reached b(set_locals ls(dec_clock u))q w ->calls_here q(strlit "memzero")a ->False.
Proof.
intros C En Al R Here;pose proof(excluded_reach mz_call mz_allow mz_table _ _ q w(C:code(set_locals ls(dec_clock u))=guest_table)(excluded_body _ _ mz_table _ _ _ _ _ _ C En Al)R)as Off.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [mz_call] in Off;
rewrite(proj2(bool_decide_spec _)eq_refl)in Off;discriminate Off.
Qed.
Lemma ev_load {F}(s:state 64 F) ev k v c:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(panLang.Load One(gas_addr(strlit "ev")k))=Some v ->gas_cell s ev k=panSem.Word c ->v=ValWord c.
Proof.
intros G E Cell;destruct(load_scalar_word _ _ _ _(gas_address_eval s _ ev k G)E)as(x & -> & M).
change(gas_cell s ev k=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
Lemma has_w_other {F}(s:state 64 F) x v k w:has_word s k w ->x<>k ->has_word(set_var x v s)k w.
Proof. unfold has_word;cbn [set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma has_w_here {F}(s:state 64 F) x w:has_word(set_var x(ValWord w)s)x w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Ltac hwt:=repeat first[exact(has_w_here _ _ _)|assumption|(apply has_w_other;[|discriminate])].
Lemma lv_eq {F}(s:state 64 F) k w v:has_word s(strlit k)w ->eval s(lv k)=Some(ValWord v) ->v=w.
Proof. unfold has_word,lv;cbn [eval];intros H E;rewrite H in E;injection E as ->;reflexivity. Qed.
Lemma add_inputs {F}(s:state 64 F) x y v:eval s(Op asm.Add [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a+b)%w.
Proof.
cbn [eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;split;[reflexivity|split;[reflexivity|]].
change(ValWord(a+(b+n2w 0))%w=ValWord(a+b)%w);rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma mul_inputs {F}(s:state 64 F) x c v:eval s(Panop Mul [x;panLang.Const c])=Some v ->
exists a,eval s x=Some(ValWord a) /\v=ValWord(a*c)%w.
Proof. cbn [eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|];try discriminate;intros[= <-];exists a;split;reflexivity. Qed.
Lemma mmap_two {A B}(f:A->option B) x0 x1 y0 y1:extra.OPT_MMAP f[x0;x1]=Some[y0;y1] ->f x0=Some y0 /\f x1=Some y1.
Proof. cbn [extra.OPT_MMAP];destruct(f x0),(f x1);intro H;try discriminate H;injection H as -> ->;auto. Qed.
Lemma mmap_two_any {A B}(f:A->option B) x0 x1 vs:extra.OPT_MMAP f[x0;x1]=Some vs ->exists y0 y1,vs=[y0;y1] /\f x0=Some y0 /\f x1=Some y1.
Proof. cbn [extra.OPT_MMAP];destruct(f x0)as[y0|],(f x1)as[y1|];intro H;try discriminate H;injection H as <-;exists y0,y1;auto. Qed.
Lemma sub_inputs {F}(s:state 64 F) x y v:eval s(Op asm.Sub [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a-b)%w.
Proof.
intro E;destruct v as[[w]|vs|nm vs];try(cbn [eval extra.OPT_MMAP] in E;destruct(eval s x)as[[[a]| |]|],(eval s y)as[[[b]| |]|];discriminate E).
destruct(subtract_inputs _ _ _ _ E)as(a & b & A & B & ->);exists a,b;auto.
Qed.
Lemma wadd(a b:word 64):w2n a+w2n b<dimword 64 ->w2n(a+b)%w=w2n a+w2n b.
Proof. intro H;unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma if_assign_skip {F} g k ex(s t:state 64 F):evaluate(If g(Assign Local k ex)panLang.Skip,s)=(None,t) ->
exists w,eval s g=Some(ValWord w) /\((w=n2w 0 /\t=s) \/(w<>n2w 0 /\exists v,eval s ex=Some v /\t=set_var k v s)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
intro E;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E;rewrite evaluate_eqn in E;cbn[evaluate_body] in E.
- left;split;[apply bool_decide_spec in Z;exact Z|congruence].
- right;split;[intro W;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|].
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E];exists v;auto.
Qed.
Lemma cmp_lower_w {F}(s:state 64 F) l r w:eval s(Cmp asm.Lower l r)=Some(ValWord w) ->
exists a b,eval s l=Some(ValWord a) /\eval s r=Some(ValWord b) /\(w<>n2w 0 ->w2n a<w2n b) /\(w=n2w 0 ->w2n b<=w2n a).
Proof.
cbn [eval];destruct(eval s l)as[[[a]|fs|m fs]|],(eval s r)as[[[b]|ys|m' ys]|];try discriminate.
cbn [word_cmp];rewrite word_lo_w2n;destruct(w2n a<?w2n b)eqn:O;intros[= <-];exists a,b;(split;[reflexivity|split;[reflexivity|]]).
- apply N.ltb_lt in O;split;[auto|intro Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
- apply N.ltb_ge in O;split;[intro N;contradiction N;reflexivity|auto].
Qed.
Lemma ev_after {F}(s:state 64 F) q:FLOOKUP(globals s |+ (strlit "frame_mem_ptr",ValWord q))(strlit "ev")=FLOOKUP(globals s)(strlit "ev").
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|reflexivity]. Qed.
Lemma if_ret_skip {F} g c(s t:state 64 F):evaluate(If g(panLang.Return c)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[destruct(eval s c);[destruct(_<=?_)|];discriminate|congruence].
Qed.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,Qz7e.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as <-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.
Example memzero_checked:checked_writes(function_body guestFn_memzero)=true /\keeps_key(strlit "ev")neutral(function_body guestFn_memzero)=true.
Proof. vm_compute;split;reflexivity. Qed.
(* A memzero run of [dst,dst+size) keeps every word at or above dst+size, and keeps ev. *)
Lemma memzero_run_keeps {F}(u z:state 64 F) args b ls rt v dst size a:code u=guest_table ->
Qz7e.entry_call u(strlit "memzero")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
has_word(set_locals ls(dec_clock u))(strlit "dst")dst ->has_word(set_locals ls(dec_clock u))(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n a ->memory z a=memory u a /\FLOOKUP(globals z)(strlit "ev")=FLOOKUP(globals u)(strlit "ev").
Proof.
intros C Entry Run D N Fit Le.
assert(Fn:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct memzero_checked as(Ck & Kev).
assert(Ce:code(set_locals ls(dec_clock u))=guest_table)by exact C.
pose proof(memzero_reached_writes _ dst size a D N Fit Le)as(T1 & T2).
assert(L:clocked_writes_separate(function_body guestFn_memzero)(set_locals ls(dec_clock u))a 0).
{ split;[intros e value s dst' v' R _;exact(T1 e value s dst' v' R)|intros e value s dst' R _;exact(T2 e value s dst' R)]. }
split.
- exact(clocked_run_cell _ _ _ _ Ce L(_,_)(reached_root _ _)Ck _ _ Run(N.le_0_l _)).
- destruct neutral_frame_globals as(Gev & _).
exact(run_keeps_key(strlit "ev")neutral Gev(_,_)Ce Kev _ _ Run).
Qed.
Theorem em_zero_dst_ordered {F}(e:state 64 F) ev mem len cap x fp sp:
code e=guest_table ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->has_word e(strlit "expand_by")x ->
gas_cell e ev 24=panSem.Word mem ->gas_cell e ev 32=panSem.Word len ->gas_cell e ev 40=panSem.Word cap ->
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->w2n ev<1099511627776 ->
w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->
forall p u args,reached em_shape e p u ->calls_here p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc p u args R Here d n A.
unfold em_shape in R.
destruct(rs_seq _ _ _ _ _ R)as[(-> & ->)|[R1|(e1 & E1 & R1)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R1)as[(-> & ->)|(w & _ & R2)];[cbn in Here;contradiction|].
destruct(negb _);destruct(rs_leaf _ _ _ _ R2 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
apply if_ret_skip in E1;subst e1.
destruct(rs_dec _ _ _ _ _ _ _ R1)as[(-> & ->)|(v1 & V1 & R2)];[cbn in Here;contradiction|].
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R2)as[(-> & ->)|(v2 & V2 & R3)];[cbn in Here;contradiction|].
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R3)as[(-> & ->)|(v3 & V3 & R4)];[cbn in Here;contradiction|].
destruct(add_inputs _ _ _ _ V3)as(a1 & b1 & A1 & B1 & ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in R4.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(C4:code e4=guest_table)by exact C.
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
set(e5:=set_var(strlit "ncap")(ValWord(cap*n2w 2)%w)e4).
assert(K6gen:forall e6,evaluate(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add [lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip,e5)=(None,e6) ->
exists nc,has_word e6(strlit "ncap")nc /\has_word e6(strlit "cap")cap /\has_word e6(strlit "len")len /\
has_word e6(strlit "nlen")(len+x)%w /\has_word e6(strlit "expand_by")x /\globals e6=globals e /\memory e6=memory e /\code e6=guest_table /\
w2n len+w2n x<=w2n nc /\w2n nc<4398046511104).
{ intros e6 E6;destruct(if_assign_skip _ _ _ _ _ E6)as(w' & G' & [(-> & ->)|(Hw & v & Ve & ->)]).
- destruct(cmp_lower_w _ _ _ _ G')as(c3 & nl3 & Cv3 & Nv3 & _ & Ge).
pose proof(fun H=>lv_eq _ _ (cap*n2w 2)%w c3 H Cv3)as L6;specialize(L6 ltac:(hwt));subst c3.
pose proof(fun H=>lv_eq _ _ (len+x)%w nl3 H Nv3)as L7;specialize(L7 ltac:(hwt));subst nl3.
specialize(Ge eq_refl);rewrite Wnl,W2 in Ge.
exists(cap*n2w 2)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite W2;lia.
- destruct(add_inputs _ _ _ _ Ve)as(a4 & b4 & A4 & B4 & ->).
pose proof(fun H=>lv_eq _ _ (len+x)%w a4 H A4)as L8;specialize(L8 ltac:(hwt));subst a4.
cbn [eval] in B4;injection B4 as <-.
exists((len+x)+n2w 1024)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite wadd by(rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;lia. }
assert(K7gen:forall(e6 e7:state 64 F) nc,has_word e6(strlit "ncap")nc ->has_word e6(strlit "cap")cap ->globals e6=globals e ->memory e6=memory e ->code e6=guest_table ->
w2n cap<=w2n nc ->evaluate(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub [lv "ncap";lv "cap"]],e6)=(None,e7) ->
exists q,w2n fp+(w2n nc-w2n cap)<=w2n q /\w2n q<=w2n sp /\globals e7=globals e |+ (strlit "frame_mem_ptr",ValWord q) /\
memory e7=memory e /\locals e7=locals e6 /\code e7=guest_table).
{ intros e6 e7 nc Hnc Hcap G6 M6 C6 Le E7.
destruct(call_none _ _ _ _ E7)as(b & ls & rt & v & z & En & Run & ->).
assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Ar & Look & _);rewrite C6 in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(m & -> & Nm & ->).
cbn [extra.OPT_MMAP] in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(subtract_inputs _ _ _ _ Vm)as(a5 & b5 & A5 & B5 & ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(frame_alloc_room(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia) Run)as(q & Room & Qs & Gz & Mz).
rewrite word_sub_w2n in Room by(apply WORD_LS;lia).
exists q;split;[exact Room|split;[exact Qs|split;[cbn [globals set_locals];rewrite Gz;cbn [globals set_locals dec_clock set_clock];rewrite G6;reflexivity|split;[cbn [memory set_locals];rewrite Mz;exact M6|split;[reflexivity|]]]]].
cbn [code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6. }
(* Facts at the state after the growth branch, for the second memzero. *)
assert(K9:forall(e9:state 64 F),evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip,e4)=(None,e9) ->
FLOOKUP(globals e9)(strlit "ev")=Some(ValWord ev) /\gas_cell e9 ev 24=panSem.Word mem /\has_word e9(strlit "len")len /\
has_word e9(strlit "expand_by")x /\code e9=guest_table /\w2n mem+(w2n len+w2n x)<=w2n sp).
{ intros e9 E9;rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval e4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(cmp_lower_w _ _ _ _ G)as(c1 & nl1 & Cv & Nv & Lt & Ge).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _ (len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
rewrite Wnl in Lt,Ge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E9.
- rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9;injection E9 as <-.
apply bool_decide_spec in Z;specialize(Ge Z).
split;[exact Ev|split;[exact M24|split;[hwt|split;[hwt|split;[exact C|lia]]]]].
- assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
unfold em_grow in E9;rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval e4(Panop Mul [lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2 & Cv2 & ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ em_grow_tail,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
change(set_locals(locals e4 |+ (strlit "ncap",ValWord(cap*n2w 2)%w))e4)with e5 in B.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
destruct(K6gen e6 Q1)as(nc & Hnc & Hcap & Hlen & Hnl & Hx6 & G6 & M6 & C6 & Le6 & Bn6).
unfold em_grow_tail in B;rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia) Q2)as(q & Room & Qs & G7 & M7 & L7 & C7).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz & lz & rz & vz & z & Ez & Rz & ->).
assert(Fz:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs & Az & Lz & _);pose proof Lz as Lz';unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_ && _)%bool in Lz;[|discriminate Lz];injection Lz as <- <- _.
destruct(mmap_two_any _ _ _ _ Az)as(y0 & y1 & -> & D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,ev_after;exact Ev).
assert(M7c:gas_cell e7 ev 24=panSem.Word mem)by(unfold gas_cell;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold has_word;rewrite L7;exact Hcap)B6)as ->.
destruct(sub_inputs _ _ _ _ D2)as(a7 & b7 & A7 & B7 & ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold has_word;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold has_word;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(We24:w2n(ev+n2w 24)%w=w2n ev+24)by(rewrite wadd;change(w2n(n2w 24:word 64))with 24;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct(memzero_run_keeps e7 z _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz
ltac:(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,We24;lia))as(Mz & Gz).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval _(gas_addr(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as <-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z))(strlit "ev")=Some(ValWord ev))by(cbn [globals set_locals];rewrite Gz;cbn [globals set_locals dec_clock set_clock];exact Ev7).
rewrite(gas_address_eval _ _ ev 40 Ev8)in Da;injection Da as <-.
unfold lv in Vv;cbn [eval locals set_locals] in Vv;rewrite L7 in Vv;unfold has_word in Hnc;rewrite Hnc in Vv;injection Vv as <-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z)(ev+n2w 24)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite We24,wadd in Eq;change(w2n(n2w 40:word 64))with 40 in *;[lia|change(dimword 64)with 18446744073709551616;lia]. }
subst e9;split;[|split;[|split;[|split;[|split]]]].
+ cbn [globals set_locals set_memory];exact Ev8.
+ unfold gas_cell;cbn [memory set_locals set_memory];rewrite Keep;cbn [memory set_locals];rewrite Mz;unfold gas_cell in M7c;exact M7c.
+ unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
+ unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
+ cbn [code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
+ lia. }
destruct(rs_seq _ _ _ _ _ R4)as[(-> & ->)|[R5|(e9 & E9 & R5)]];[cbn in Here;contradiction| |].
- destruct(rs_if _ _ _ _ _ _ R5)as[(-> & ->)|(w & G & R6)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Tk;
[|destruct(rs_leaf _ _ _ _ R6 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction].
destruct(cmp_lower_w _ _ _ _ G)as(c1 & nl1 & Cv & Nv & Lt & _).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _ (len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
assert(Wn0:w<>n2w 0)by(intro Z;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Tk;discriminate Tk).
specialize(Lt Wn0);rewrite Wnl in Lt.
unfold em_grow in R6.
destruct(rs_dec _ _ _ _ _ _ _ R6)as[(-> & ->)|(v5 & V5 & R7)];[cbn in Here;contradiction|].
destruct(mul_inputs _ _ _ _ V5)as(c2 & Cv2 & ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
fold e5 in R7.
destruct(rs_seq _ _ _ _ _ R7)as[(-> & ->)|[R8|(e6 & E6 & R8)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R8)as[(-> & ->)|(w' & _ & R9)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w'=n2w 0)));destruct(rs_leaf _ _ _ _ R9 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
destruct(K6gen e6 E6)as(nc & Hnc & Hcap & Hlen & Hnl & Hx6 & G6 & M6 & C6 & Le6 & Bn6).
unfold em_grow_tail in R8.
destruct(rs_seq _ _ _ _ _ R8)as[(-> & ->)|[R9|(e7 & E7 & R9)]];[cbn in Here;contradiction| |].
{ destruct(rs_call _ _ _ _ _ _ R9)as[(-> & ->)|(b & ls & rt & En & Rb)];[cbn in Here;destruct Here as[Ef _];discriminate Ef|].
exfalso;exact(mz_inside e6 _ _ _ _ _ _ _ _ C6 En ltac:(vm_compute;reflexivity) Rb Here). }
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia) E7)as(q & Room & Qs & G7 & M7 & L7 & C7).
destruct(rs_seq _ _ _ _ _ R9)as[(-> & ->)|[R10|(e8 & E8 & R10)]];[cbn in Here;contradiction| |].
+ destruct(rs_call _ _ _ _ _ _ R10)as[(-> & ->)|(b' & ls' & rt' & En' & Rb')].
* cbn [calls_here] in Here;destruct Here as[_ Ha];subst args;destruct(mmap_two _ _ _ _ _ A)as(D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & Hd);injection Hd as ->.
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,ev_after;exact Ev).
assert(M7c:gas_cell e7 ev 24=panSem.Word mem)by(unfold gas_cell;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold has_word;rewrite L7;exact Hcap)B6)as ->.
destruct(subtract_inputs _ _ _ _ D2)as(a7 & b7 & A7 & B7 & ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold has_word;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold has_word;rewrite L7;exact Hcap)B7)as ->.
rewrite word_sub_w2n by(apply WORD_LS;lia);rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
* exfalso;exact(mz_inside e7 _ _ _ _ _ _ _ _ C7 En' ltac:(vm_compute;reflexivity) Rb' Here).
+ destruct(rs_leaf _ _ _ _ R10 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
- destruct(K9 e9 E9)as(Ev9 & M9 & Hl9 & Hx9 & C9 & Bd9).
unfold em_tail in R5.
destruct(rs_seq _ _ _ _ _ R5)as[(-> & ->)|[R6|(e10 & E10 & R6)]];[cbn in Here;contradiction| |].
+ destruct(rs_call _ _ _ _ _ _ R6)as[(-> & ->)|(b' & ls' & rt' & En' & Rb')].
* cbn [calls_here] in Here;destruct Here as[_ Ha];subst args;destruct(mmap_two _ _ _ _ _ A)as(D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & Hd);injection Hd as ->.
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M9)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
pose proof(lv_eq _ _ _ n Hx9 D2)as ->.
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
* exfalso;exact(mz_inside e9 _ _ _ _ _ _ _ _ C9 En' ltac:(vm_compute;reflexivity) Rb' Here).
+ destruct(rs_seq _ _ _ _ _ R6)as[(-> & ->)|[R7|(e11 & _ & R7)]];[cbn in Here;contradiction| |];
destruct(rs_leaf _ _ _ _ R7 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
Qed.
End Qzfb8.

Module Qzfb9.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz2f8.
Import list.
Import alist.
Import Qzee8 Qz4b Qz337 Qz7f Qz431 Qz48 Qz49 Qz2a8 Qz2f4 Qz976 Qz93f.
Import Qz7e Qz1a3 Qz31f Qz942 Qz2f5 Qzdb Qz3e Qz2b8 Qz1a2 Qz2f9 Qz2b7.
Open Scope N_scope.
Import combin.
Import Qzfb8 Qz8c Qz93e.
Local Opaque evaluate guest_table.
(* Preservation of the frame-memory invariant across extend_memory. *)
Lemma store_one(a:word 64) w dm m m':mem_stores a[w]dm m=Some m' ->m' a=w.
Proof.
cbn [mem_stores];unfold mem_store;destruct(classical_dec _);intro H;[|discriminate H].
injection H as <-;rewrite APPLY_UPDATE_THM;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
Qed.


Example mz_closed:forallb(Qz2f5.entry_ok(strlit "frame_mem_ptr")(fun _=>false))(functions guestAst)=true /\
forallb(Qz2f5.entry_ok(strlit "scratch_ptr")(fun _=>false))(functions guestAst)=true /\
keeps_key(strlit "frame_mem_ptr")(fun _=>false)(function_body guestFn_memzero)=true /\keeps_key(strlit "scratch_ptr")(fun _=>false)(function_body guestFn_memzero)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* The growth branch: the frame memory stays below frame_mem_ptr and covers nlen. *)
Theorem em_grow_eff {F}(s4 s9:state 64 F) ev mem cap nl len x fp sp:
code s4=guest_table ->FLOOKUP(globals s4)(strlit "ev")=Some(ValWord ev) ->
gas_cell s4 ev 24=panSem.Word mem ->gas_cell s4 ev 40=panSem.Word cap ->
FLOOKUP(globals s4)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s4)(strlit "scratch_ptr")=Some(ValWord sp) ->
has_word s4(strlit "cap")cap ->has_word s4(strlit "len")len ->has_word s4(strlit "nlen")nl ->has_word s4(strlit "expand_by")x ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->w2n nl<1099511627776 ->w2n cap<1099511627776 ->
evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip,s4)=(None,s9) ->
exists cap9 fp9,FLOOKUP(globals s9)(strlit "ev")=Some(ValWord ev) /\gas_cell s9 ev 24=panSem.Word mem /\gas_cell s9 ev 40=panSem.Word cap9 /\
FLOOKUP(globals s9)(strlit "frame_mem_ptr")=Some(ValWord fp9) /\FLOOKUP(globals s9)(strlit "scratch_ptr")=Some(ValWord sp) /\
has_word s9(strlit "len")len /\has_word s9(strlit "nlen")nl /\has_word s9(strlit "expand_by")x /\code s9=guest_table /\
w2n mem+w2n cap9<=w2n fp9 /\w2n fp9<=w2n sp /\w2n nl<=w2n cap9.
Proof.
intros C Ev M24 M40 Fp Sp Hcap0 Hlen0 Hnl0 Hx0 Lm Lf Hev Bev Bnl Bc E9.
rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval s4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(cmp_lower_w _ _ _ _ G)as(c1 & nl1 & Cv & Nv & Lt & Ge).
pose proof(lv_eq _ _ _ c1 Hcap0 Cv)as ->;pose proof(lv_eq _ _ _ nl1 Hnl0 Nv)as ->.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E9.
{ rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9;injection E9 as <-.
apply bool_decide_spec in Z;specialize(Ge Z).
exists cap,fp;repeat split;assumption. }
assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold em_grow in E9;rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval s4(Panop Mul [lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2 & Cv2 & ->).
pose proof(lv_eq _ _ _ c2 Hcap0 Cv2)as ->.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ em_grow_tail,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
set(e5:=set_locals(locals s4 |+ (strlit "ncap",ValWord(cap*n2w 2)%w))s4)in B.
assert(H5:has_word e5(strlit "ncap")(cap*n2w 2)%w)by(exact(has_w_here s4(strlit "ncap")(cap*n2w 2)%w)).
assert(Hc5:has_word e5(strlit "cap")cap)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hcap0|discriminate]).
assert(Hl5:has_word e5(strlit "len")len)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hlen0|discriminate]).
assert(Hn5:has_word e5(strlit "nlen")nl)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hnl0|discriminate]).
assert(Hx5:has_word e5(strlit "expand_by")x)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hx0|discriminate]).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
(* the ncap adjustment *)
assert(K6:exists nc,has_word e6(strlit "ncap")nc /\has_word e6(strlit "cap")cap /\has_word e6(strlit "len")len /\
has_word e6(strlit "nlen")nl /\has_word e6(strlit "expand_by")x /\globals e6=globals s4 /\memory e6=memory s4 /\code e6=guest_table /\
w2n nl<=w2n nc /\w2n nc<4398046511104).
{ destruct(if_assign_skip _ _ _ _ _ Q1)as(w' & G' & [(-> & ->)|(Hw & v & Ve & ->)]).
- destruct(cmp_lower_w _ _ _ _ G')as(c3 & nl3 & Cv3 & Nv3 & _ & Ge').
pose proof(lv_eq _ _ _ c3 H5 Cv3)as ->;pose proof(lv_eq _ _ _ nl3 Hn5 Nv3)as ->.
specialize(Ge' eq_refl);rewrite W2 in Ge'.
exists(cap*n2w 2)%w;repeat split;try assumption;try reflexivity;rewrite W2;lia.
- destruct(add_inputs _ _ _ _ Ve)as(a4 & b4 & A4 & B4 & ->).
pose proof(lv_eq _ _ _ a4 Hn5 A4)as ->;cbn [eval] in B4;injection B4 as <-.
exists(nl+n2w 1024)%w;split;[exact(has_w_here _ _ _)|].
split;[apply has_w_other;[exact Hc5|discriminate]|split;[apply has_w_other;[exact Hl5|discriminate]|]].
split;[apply has_w_other;[exact Hn5|discriminate]|split;[apply has_w_other;[exact Hx5|discriminate]|]].
split;[reflexivity|split;[reflexivity|split;[exact C|]]].
rewrite wadd by(change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1024:word 64))with 1024;lia. }
destruct K6 as(nc & Hnc & Hcap & Hlen & Hnl & Hx6 & G6 & M6 & C6 & Le6 & Bn6).
unfold em_grow_tail in B;rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
(* frame_mem_alloc(ncap-cap) *)
destruct(call_none _ _ _ _ Q2)as(b & ls & rt & v & z & En & Run & ->).
assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Ar & Look & _);rewrite C6 in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(m & -> & Nm & ->).
cbn [extra.OPT_MMAP] in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(subtract_inputs _ _ _ _ Vm)as(a5 & b5 & A5 & B5 & ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(frame_alloc_room(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia) Run)as(q & Room & Qs & Gz & Mz).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
rewrite Wnc in Room.
set(e7:=set_locals(locals e6)z) in B.
assert(G7:globals e7=globals s4 |+ (strlit "frame_mem_ptr",ValWord q))by(unfold e7;cbn [globals set_locals];rewrite Gz;cbn [globals set_locals dec_clock set_clock];rewrite G6;reflexivity).
assert(M7:memory e7=memory s4)by(unfold e7;cbn [memory set_locals];rewrite Mz;exact M6).
assert(L7:locals e7=locals e6)by reflexivity.
assert(C7:code e7=guest_table)by(unfold e7;cbn [code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6).
clearbody e7.
(* memzero(mem+cap,ncap-cap) *)
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz & lz & rz & vz & z2 & Ez & Rz & ->).
assert(Fz:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' & Az & Lz & _);unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_ && _)%bool in Lz;[|discriminate Lz];injection Lz as <- <- _.
destruct(mmap_two_any _ _ _ _ Az)as(y0 & y1 & -> & D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,ev_after;exact Ev).
assert(M7c:gas_cell e7 ev 24=panSem.Word mem)by(unfold gas_cell;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold has_word;rewrite L7;exact Hcap)B6)as ->.
destruct(sub_inputs _ _ _ _ D2)as(a7 & b7 & A7 & B7 & ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold has_word;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold has_word;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "dst")(mem+cap)%w)
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "n")(n2w(w2n(nc-cap)%w)))
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(memzero_run_keeps e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz Hd Hn
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz24 & Gzev).
destruct(memzero_run_keeps e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 40)%w C7 Ez Rz Hd Hn
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz40 & _).
destruct mz_closed as(T1 & T2 & K1 & K2).
assert(Cze:code(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))=guest_table)by exact C7.
pose proof(run_keeps_key(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(run_keeps_key(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
(* st ev+40,ncap *)
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval _(gas_addr(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as <-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z2))(strlit "ev")=Some(ValWord ev))by(cbn [globals set_locals];rewrite Gzev;cbn [globals set_locals dec_clock set_clock];exact Ev7).
rewrite(gas_address_eval _ _ ev 40 Ev8)in Da;injection Da as <-.
unfold lv in Vv;cbn [eval locals set_locals] in Vv;rewrite L7 in Vv;unfold has_word in Hnc;rewrite Hnc in Vv;injection Vv as <-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z2)(ev+n2w 24)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(store_one _ _ _ _ _ Sm)as New.
subst s9;exists nc,q;split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- cbn [globals set_locals set_memory];exact Ev8.
- unfold gas_cell;cbn [memory set_locals set_memory];rewrite Keep;cbn [memory set_locals];rewrite Mz24;unfold gas_cell in M7c;exact M7c.
- unfold gas_cell;cbn [memory set_locals set_memory];exact New.
- cbn [globals set_locals set_memory];rewrite Fz2;change(FLOOKUP(globals e7)(strlit "frame_mem_ptr")=Some(ValWord q));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- cbn [globals set_locals set_memory];rewrite Sz2;change(FLOOKUP(globals e7)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact Sp].
- unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
- unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hnl.
- unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
- cbn [code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
- lia.
- exact Qs.
- lia.
Qed.
Lemma seq_cases2 {F} a b(s t:state 64 F) r:evaluate(Seq a b,s)=(r,t) ->
(exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as <- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma ret_state {F} c(s t:state 64 F) r:evaluate(panLang.Return c,s)=(r,t) ->memory t=memory s /\globals t=globals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s c);[destruct(_<=?_)|];intro H;injection H as _ <-;split;reflexivity. Qed.
Lemma if_ret_some {F} g c(s t:state 64 F) r:evaluate(If g(panLang.Return c)panLang.Skip,s)=(Some r,t) ->memory t=memory s /\globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try(intro H;injection H as _ <-;split;reflexivity).
destruct(negb _);[exact(ret_state c s t (Some r))|rewrite evaluate_eqn;cbn[evaluate_body];discriminate].
Qed.
Example em_no_return:no_return(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip)=true /\
no_return(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add [panLang.Load One(gas_addr(strlit "ev")24);lv "len"];lv "expand_by"])=true /\
no_return(panLang.Store(gas_addr(strlit "ev")32)(lv "nlen"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* A completed extend_memory run restores the frame-memory invariant with len' = nlen. *)
End Qzfb9.

Module Qzfba.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz2f8.
Import list.
Import alist.
Import Qzee8 Qz4b Qz337 Qz7f Qz431 Qz48 Qz49 Qz2a8 Qz2f4 Qz976 Qz93f.
Import Qz7e Qz1a3 Qz31f Qz942 Qz2f5 Qzdb Qz3e Qz2b8 Qz1a2 Qz2f9 Qz2b7.
Open Scope N_scope.
Import combin.
Import Qzfb8 Qz8c Qz93e.
Local Opaque evaluate guest_table.
Import Qzfb9.
(* em_run_fmi with the exact new length: a completed extend_memory run leaves [ev+32] = len+expand_by. *)
Theorem em_run_len {F}(e t:state 64 F) ev mem len cap x fp sp v:
code e=guest_table ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->has_word e(strlit "expand_by")x ->
gas_cell e ev 24=panSem.Word mem ->gas_cell e ev 32=panSem.Word len ->gas_cell e ev 40=panSem.Word cap ->
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->
w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->
evaluate(em_shape,e)=(Some(panSem.Return v),t) ->
exists len' cap' fp',gas_cell t ev 24=panSem.Word mem /\gas_cell t ev 32=panSem.Word len' /\gas_cell t ev 40=panSem.Word cap' /\
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\w2n mem+w2n cap'<=w2n fp' /\w2n fp'<=w2n sp /\w2n len'<=w2n cap' /\len'=(len+x)%w.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc E.
destruct em_no_return as(NR1 & NR2 & NR3).
unfold em_shape in E;destruct(seq_cases2 _ _ _ _ _ E)as[(r' & Er & Eg)|(u0 & Eg & E1)].
{ destruct(if_ret_some _ _ _ _ _ Eg)as(Mt & Gt);exists len,cap,fp;unfold gas_cell in *;rewrite Mt,Gt.
assert(X0:x=n2w 0).
{ rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;unfold lv in Eg;cbn[eval]in Eg;unfold has_word in X;rewrite X in Eg.
cbn in Eg;destruct(bool_decide(x=n2w 0))eqn:B;[apply bool_decide_spec in B;exact B|].
rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;discriminate Eg. }
subst x;repeat split;try assumption;rewrite(proj1 WORD_ADD_0);reflexivity. }
apply if_ret_skip in Eg;subst u0.
destruct(returned_decl _ _ _ _ _ _ _ E1)as(v1 & u1 & V1 & E2 & ->).
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(v2 & u2 & V2 & E3 & ->).
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v3 & u3 & V3 & E4 & ->).
destruct(add_inputs _ _ _ _ V3)as(a1 & b1 & A1 & B1 & ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in E4.
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR1 _ _ H w eq_refl)E4)as(s9 & E9 & E5).
assert(G4:globals e4=globals e)by reflexivity.
assert(Mm4:memory e4=memory e)by reflexivity.
assert(C4:code e4=guest_table)by exact C.
destruct(em_grow_eff e4 s9 ev mem cap(len+x)%w len x fp sp C4 ltac:(rewrite G4;exact Ev)ltac:(unfold gas_cell;rewrite Mm4;exact M24)
ltac:(unfold gas_cell;rewrite Mm4;exact M40)ltac:(rewrite G4;exact Fp)ltac:(rewrite G4;exact Sp)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)
ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)Lm Lf Hev Bev ltac:(lia)Bc E9)
as(cap9 & fp9 & Ev9 & M924 & M940 & Fp9 & Sp9 & Hl9 & Hn9 & Hx9 & C9 & Lm9 & Lf9 & Lc9).
rewrite Wnl in Lc9.
unfold em_tail in E5.
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR2 _ _ H w eq_refl)E5)as(s10 & Q3 & E6).
destruct(call_none _ _ _ _ Q3)as(bz & lz & rz & vz & z2 & Ez & Rz & ->).
assert(Fz:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' & Az & Lz & _);unfold lookup_code in Lz;rewrite C9,Fz in Lz.
destruct(_ && _)%bool in Lz;[|discriminate Lz];injection Lz as <- <- _.
destruct(mmap_two_any _ _ _ _ Az)as(y0 & y1 & -> & D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & ->).
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M924)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
assert(y1=ValWord x)as ->by(unfold lv in D2;cbn [eval] in D2;unfold has_word in Hx9;rewrite Hx9 in D2;injection D2 as <-;reflexivity).
assert(Wml:w2n(mem+len)%w=w2n mem+w2n len)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "dst")(mem+len)%w)
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "n")(n2w(w2n x)))
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Bx:w2n x+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(memzero_run_keeps s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 24)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz24 & Gzev).
destruct(memzero_run_keeps s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 40)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz40 & _).
destruct mz_closed as(T1 & T2 & K1 & K2).
assert(Cze:code(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))=guest_table)by exact C9.
pose proof(run_keeps_key(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(run_keeps_key(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
set(s10:=set_locals(locals s9)z2)in E6.
assert(Ev10:FLOOKUP(globals s10)(strlit "ev")=Some(ValWord ev))by(unfold s10;cbn [globals set_locals];rewrite Gzev;exact Ev9).
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR3 _ _ H w eq_refl)E6)as(s11 & B & E7).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval _(gas_addr(strlit "ev")32))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "nlen"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as <-.
rewrite(gas_address_eval _ _ ev 32 Ev10)in Da;injection Da as <-.
unfold lv in Vv;cbn [eval locals set_locals] in Vv;unfold s10 in Vv;cbn [locals set_locals] in Vv;unfold has_word in Hn9;rewrite Hn9 in Vv;injection Vv as <-.
assert(Keep24:mm(ev+n2w 24)%w=memory s10(ev+n2w 24)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
assert(Keep40:mm(ev+n2w 40)%w=memory s10(ev+n2w 40)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(store_one _ _ _ _ _ Sm)as New.
destruct(ret_state _ _ _ _ E7)as(Mt & Gt).
exists(len+x)%w,cap9,fp9;unfold gas_cell;cbn [memory globals set_locals];rewrite Mt,Gt;cbn [memory globals set_memory].
unfold gas_cell in M924,M940;unfold s10 in Keep24,Keep40,Ev10;cbn [memory globals set_locals] in Keep24,Keep40,Ev10.
rewrite Keep24,Keep40,Mz24,Mz40;unfold s10;cbn [globals set_locals];rewrite Fz2,Sz2,Gzev;cbn [globals set_locals dec_clock set_clock].
repeat split;try assumption;try lia;reflexivity.
Qed.
End Qzfba.

Module Qzfbb.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz2f8.
Import list.
Import alist.
Import Qzee8 Qz4b Qz337 Qz7f Qz431 Qz48 Qz49 Qz2a8 Qz2f4 Qz976 Qz93f.
Import Qz7e Qz1a3 Qz31f Qz942 Qz2f5 Qzdb Qz3e Qz2b8 Qz1a2 Qz2f9 Qz2b7.
Import Qzfb8 Qzf95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Example expand_is:Qzf95.expand_body=em_shape.
Proof. vm_compute;reflexivity. Qed.
(* The same bound for the guest's extend_memory body. *)
End Qzfbb.

Module Qzfbc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa Qz464.
Example single_quote_read_only:arithmetic_read_only (arithmetic_reader 5)(function_body guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qzfb7.
(* Coverage after charge_with_memory: a completed charge leaves frame memory covering
   sat(start)+sat(size) (or size saturates to 0). Step 1: the cost1 call inside charge_with_memory. *)
Lemma bound_coverage_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
w2n dl<137438953472 /\w2n dl mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
f<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & dl & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A Fin.
eapply(single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
Import Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a6 Qz7f Qzfa8 Qza8 Qz941 Qz152 Qz2e4 Qzda Qzf95 Qz46.
Local Opaque guest_table evaluate.
Example add_read_only:arithmetic_read_only(arithmetic_reader 5)(function_body guestFn_add_sat)=true.
Proof. vm_compute;reflexivity. Qed.
(* Step 2: the whole charge_with_memory. With a payable gas bound, a completed run cannot have
   quoted the saturated fee, so the expansion covers sat(start)+sat(size), and extend_memory
   leaves [ev+32] = cur + delta with the frame-memory invariant. *)
End Qzfbc.

Module Qzfbd.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import alignment.
Import Qzeea.
(* Address contracts for raw writer sites, proving the marked and the current-record exclusions
   together. protected_cell rec ev = marked_cells rec ev (the residual_marked target) or the current
   frame record [ev, ev+280) (the residual_record target). *)
Definition protected_cell(rec ev a:word 64):=marked_cells rec ev a \/(w2n ev<=w2n a /\w2n a<w2n ev+280).


(* Reusable: a word range [dst, dst+8n) with no wrap misses every address outside it. *)
Lemma outside_misses(a dst:word 64) ws:w2n dst+8*N.of_nat(length ws)<dimword 64 ->
(w2n a<w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;subst a;lia.
- assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply frame_slot_offset;lia. }
apply IH;rewrite Step;lia.
Qed.
(* op_mstore8: st8 MEM_PTR(s) with MEM_PTR(s) = [ev+24]+s. Under the frame-memory invariant
   (mem+cap <= frame_mem_ptr <= scratch_ptr <= cur_cont) and s < len <= cap (after
   charge_with_memory's expansion), the byte lies below cur_cont, so its word misses every
   protected cell. *)


(* stack_push: st [ev+8]+sp*32, v with sp < cap, v at most 4 words. The live stack block
   [base, base+32cap) lies below ev and either below cur_cont or above the record's protected
   prefix [rec, rec+64) (the initial block from frame_new sits between rec+CK_SIZE and ev; grown
   blocks come from scratch below cur_cont). *)
End Qzfbd.

Module Qzfbe.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfbc Qzfbd Qzfb1 Qz1a8 Qz431 Qz11f Qz464 Qz2f4 Qz2f5 Qz942 Qzfb8 Qz152 Qz2e4 Qzd8a.
(* The op_mstore8 writer site: at the reached st8 MEM_PTR(s) the destination byte lies below
   cur_cont, so it misses every protected cell (marked + current record). *)
Definition ms_body:=function_body guestFn_op_mstore8.
Definition ms_t1:=match ms_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t2:=match ms_t1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t3:=match ms_t2 with Seq _ q=>q|_=>panLang.Skip end.
Definition ms_cwm:=match ms_t2 with Seq c _=>c|_=>panLang.Skip end.
Definition ms_t4:=match ms_t3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_store:=match ms_t4 with Seq a _=>a|_=>panLang.Skip end.
Definition ms_t5:=match ms_t4 with Seq _ b=>b|_=>panLang.Skip end.
Definition quad:shape:=Comb[One;One;One;One].
Example ms_shape:
ms_body=DecCall(strlit "start")quad(strlit "stack_pop")[]ms_t1 /\
ms_t1=DecCall(strlit "value")quad(strlit "stack_pop")[]ms_t2 /\
ms_t2=Seq ms_cwm ms_t3 /\
ms_cwm=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
ms_t3=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]ms_t4 /\
ms_t4=Seq ms_store ms_t5 /\
ms_store=StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 24)]);Var Local(strlit "s")])
(Op asm.And[RField 0(Var Local(strlit "value"));panLang.Const(n2w 255)]) /\
ms_t5=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition mem_ptr_mark(p:prog 64):bool:=match p with
|StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global g;panLang.Const k]);Var Local _])_=>bool_decide(g=strlit "ev")&&(w2n k=?24)
|_=>false end.
Definition callees_of3(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_ms(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_ms n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of3 it))(List.map fst(functions guestAst))) end.
Definition ms_reach:=Eval vm_compute in grow_ms 30[strlit "op_mstore8"].
Definition mr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))ms_reach).
Example mr_table:forallb(excluded_entry mem_ptr_mark mr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mr_callees:mr(strlit "stack_pop")=true /\mr(strlit "charge_with_memory")=true /\mr(strlit "sat_word")=true /\mr(strlit "pc_add")=true /\
mem_ptr_mark ms_store=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example sat_read_only:arithmetic_read_only(arithmetic_reader 5)(function_body guestFn_sat_word)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma ms_no_callee {F}(s:state 64 F) f args body ls rt q u:code s=guest_table ->entry_call s f args body ls rt ->mr f=true ->
mem_ptr_mark q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(excluded_body mem_ptr_mark mr mr_table s f args body ls rt C E A)as X.
pose proof(excluded_reach mem_ptr_mark mr mr_table body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma ms_decall {F}(s:state 64 F) k sh f args q tg u:code s=guest_table ->mr f=true ->mem_ptr_mark tg=true ->
reached(DecCall k sh f args q)s tg u ->
exists val z body ls rt,entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(ms_no_callee _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma ms_seqcall {F}(s:state 64 F) f args q tg u:code s=guest_table ->mr f=true ->mem_ptr_mark tg=true ->
reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->
exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(reach_first _ _ _ _ More)as[(Eq & _)|(p' & st' & Step' & More')].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(ms_no_callee _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Import Qz106 Qze2.
Lemma entry_body {F}(s:state 64 F) f args b ls rt ps body sh:code s=guest_table ->entry_call s f args b ls rt ->
FLOOKUP guest_table f=Some(ps,(body,sh)) ->b=body.
Proof.
intros C(vs & _ & L & _) D;unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
End Qzfbe.

Module Qzfbf.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfbd Qzfae Qz4f3 Qzf21 Qz4f1 Qz431 Qzfb8 Qz152 Qz2e4 Qzd8a Qzed7 Qzedb Qz4ac Qz2f5 Qz942.
(* The stack_push writer site: the reached slot store st [ev+8]+sp*32, v misses every protected cell. *)
Definition sp_body:=function_body guestFn_stack_push.
Definition sp_t1:=match sp_body with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sp_t2:=match sp_t1 with Dec _ _ _ q=>q|_=>panLang.Skip end.


Definition sp_r1:=match sp_t2 with Seq _ r=>r|_=>panLang.Skip end.


Definition sp_r2:=match sp_r1 with Seq _ r=>r|_=>panLang.Skip end.
Definition sp_slot:=match sp_r2 with Seq a _=>a|_=>panLang.Skip end.








Definition callees_of4(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_sp(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_sp n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of4 it))(List.map fst(functions guestAst))) end.










Local Opaque guest_table evaluate.


Lemma raise_some {F}(s t:state 64 F) x ex r:evaluate(Raise x ex,s)=(r,t) ->r<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with |- context[match ?x with _=>_ end]=>destruct x end;intro E;injection E as <- _;discriminate. Qed.


Lemma if_raise_skip {F}(s t:state 64 F) g x ex:evaluate(If g(Raise x ex)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _).
- destruct(evaluate(Raise x ex,s))as[rr u]eqn:Rz in E;pose proof(raise_some _ _ _ _ _ Rz)as Nz;injection E as -> _;contradiction.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity.
Qed.
End Qzfbf.

Module Qzfc0.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0.
(* Stack-field companion to FrameFieldSites: outside stack_push (the writer of the stack fields) and
   set_retdata (whose EV_RETDATA_CAP store has a coarse syntactic size bound for its scalar parameter
   n; it never writes offsets 8 or 232), no ev+k store touches the operand-stack fields
   [ev+8, ev+16) (EV_STACK) or [ev+232, ev+240) (EV_STACK_CAP). The three-field interface of
   FrameFieldSites is unchanged. *)
Definition sfits(k:word 64)(n:N):bool:=(w2n k+8*n<=?8)||((16<=?w2n k)&&(w2n k+8*n<=?232))||((240<=?w2n k)&&(w2n k+8*n<=?280)).
Definition smark(p:prog 64):bool:=match p with
|panLang.Store dst v=>match ev_offset dst with Some k=>negb(if dest_site v then sfits k 1 else
match full_bound v with Some n=>sfits k n |None=>false end) |None=>false end
|StoreByte dst _=>match ev_offset dst with Some k=>negb(sfits k 1) |None=>false end
|_=>false end.










Local Opaque guest_table.
End Qzfc0.

Module Qzfc1.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
(* FieldF for the frame fragments of start_child and finish_child. Under plain reach none of
   child_prelude, frame_start, fin_post, fin_tail can reach extend_memory/_cost2 (em_reach is the set
   of functions that can), and with calls restricted to the other functions no ev+k store overlaps
   [ev+24,ev+48). Such a fragment keeps the running frame's field cells, given the residual
   obligation for raw stores that are not ev+k sites (residual_field), as for residual_marked. *)
Definition callees_of(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_em(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_em n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of it))(List.map fst(functions guestAst))) end.
Definition em_reach:=Eval vm_compute in grow_em 30[strlit "extend_memory";strlit "extend_memory_cost2"].
Definition nr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))em_reach).
End Qzfc1.

Module Qzfc2.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfc0 Qzfc1 Qz3e.
(* set_retdata's local scalar store: inside a set_retdata run every reached ev+k store misses the
   stack fields. In set_retdata's own frame the parameter n stays the word it was called with (no
   rebinding of n, sub-statements framed for n), so 'st ev+EV_RETDATA_CAP, n' writes one word at 216.
   Callee frames (alloc, memcpy, ...) never reach stack_push or set_retdata and are covered by the
   guest-wide stack-field mark. *)
Definition callees_of2(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_st(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_st n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of2 it))(List.map fst(functions guestAst))) end.
Definition st_reach:=Eval vm_compute in grow_st 30[strlit "stack_push";strlit "set_retdata"].
Definition ns(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))st_reach).


Definition n_key:=strlit "n".




Fixpoint keeps_n(p:prog 64):bool:=match p with
|Seq a b=>framed n_key a && keeps_n a && keeps_n b
|If _ a b=>keeps_n a && keeps_n b
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(k=n_key)) && keeps_n b
|While _ b=>framed n_key b && keeps_n b
|panLang.Call(Some(_,Some(_,(k,h))))_ _=>negb(bool_decide(k=n_key)) && keeps_n h
|_=>true end.
End Qzfc2.

Module Qzfc3.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfbe Qzfbf Qzfbd Qzef4 Qzfbc Qzd8a Qzfc2 Qzfc0.
(* Writer sites in the wrapper-wide residual form: any reached store carrying a site's syntactic
   mark lies in that site's function, and with the function's entry invariant at every call the
   store misses every protected cell of the frame current at the store. *)
Section AvMark.
Context(mark:prog 64->bool)(W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||excludes_site mark(fun _=>true)(fst(snd(snd it))))(functions guestAst)=true.




Local Opaque guest_table.






End AvMark.


















(* set_retdata in residual form: a reached store either lies outside every set_retdata call, or it is
   inside one and, when it is an ev+k store, misses the stack fields of the frame current at it. *)
End Qzfc3.

Module Qzfc4.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa4 Qzfa3 Qz198.
Import RunInv Qzfac Qzfad Qzfae Qzfa2 Qzfc3 Qz4ac Qzfbe Qzfbf Qzfbb Qzf95 Qzd8a Qz2f5 Qz942 Qzedb.
(* The handler step for the memory companion. run_comp ev rec is the running frame's part:
   [ev+24/32/40] = mem/len/cap with mem+cap <= frame_mem_ptr, len <= cap, len mod 32 = 0, the
   operand stack placed beside cur_cont, and ev/cur_cont fixed. (frame_mem_ptr <= scratch_ptr <= rec is
   frame_inv's scratch_order, carried by disp_run.) It is preserved along a handler run via run_inv,
   with extend_memory and stack_push as summarized families. *)
Definition run_comp {F}(ev rec:word 64)(s:state 64 F):=
(exists mem len cap fp:word 64,gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word len /\gas_cell s ev 40=panSem.Word cap /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n mem+w2n cap<=w2n fp /\w2n len<=w2n cap /\w2n len mod 32=0) /\
stack_beside_rec s ev rec /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec).




Definition hw(f:funname):bool:=bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "stack_push").
(* The extend_memory family summary: an aligned request at an entry in scratch_order(rec) keeps run_comp. *)


Section HandlerStep.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->run_comp ev rec u ->evaluate(q,u)=(r,t) ->run_comp ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->run_comp ev rec u ->run_comp ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "extend_memory")args ->
entry_call s(strlit "extend_memory")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->run_comp ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "stack_push")args ->
entry_call s(strlit "stack_push")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->run_comp ev rec z.


End HandlerStep.
(* Entry-layout extraction for the writer sites from the running-frame companion and frame facts. *)
End Qzfc4.

Module Qzfc5.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz942 Qzee7 Qz2f5 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import RunInv Qzfc4 Qzfb8 Qz93f Qz2b8.
(* Leaf contract reduction for the memory companion: run_comp reads only the five cells ev+8,
   ev+24, ev+32, ev+40, ev+232 and the globals ev, cur_cont, frame_mem_ptr. A checked leaf that keeps
   those globals, and whose store (if any) misses those cells, keeps run_comp. *)
Definition comp_cell(ev a:word 64):Prop:=a=(ev+n2w 8)%w \/a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w \/a=(ev+n2w 232)%w.
End Qzfc5.

Module Qzfc6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfc4 Qzfbf Qzfae Qz4f3 Qzf21 Qzf20 Qz4ed Qzedb Qzfbd Qz49 Qz2a0 Qz131 Qzfb8 Qzfb9 Qz152 Qz2e4 Qzd8a Qz2f5 Qz942 Qz4ac Qz93e Qz8c Qz4f1.
(* The stack_push family summary for handler_comp: a normal stack_push return keeps run_comp. *)
Lemma store_keeps {F}(s t:state 64 F) a e r c:evaluate(panLang.Store a e,s)=(r,t) ->
(forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words c dst(flatten v)) ->
memory t c=memory s c /\globals t=globals s.
Proof.
intros Run Miss;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s a)as[[[addr]| | ]|]eqn:A;try(injection Run as _ <-;split;reflexivity).
destruct(eval s e)as[v|]eqn:E;[|injection Run as _ <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[mem|]eqn:Put;injection Run as _ <-;[|split;reflexivity].
split;[exact(misses_words_sound c addr _ _ _ _(Miss addr v eq_refl eq_refl)Put)|reflexivity].
Qed.
Example push_tail_shape:push_tail=Seq sp_slot(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)])
(Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))(panLang.Return(panLang.Const(n2w 0)))) /\
falls_through sp_slot=true /\falls_through(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)])
(Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))=true /\no_return stack_growth_test=true /\after_growth=sp_r1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guest_table evaluate.






Lemma off_le(ev:word 64):frame_record ev ->forall o,o<280 ->w2n ev<=w2n(ev+n2w o)%w.
Proof. intros Fr o Ho;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma off_ne(ev:word 64):frame_record ev ->forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w.
Proof.
intros Fr o o' H1 H2 Ne Eq;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzfc6.

Module Qzfc7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz19d Qz2b8.
Open Scope N_scope.
Import Qz5 Qz7e Qz19d Qz2b8.
Open Scope N_scope.
Import Qz93e Qz942 Qz943.
Open Scope N_scope.
(* Fragments that never end in an EvmErr exception: no Raise EvmErr, and every callee is in a
   set of functions whose bodies satisfy the same check. *)
Import Qz944.
(* Functions whose whole call closure raises only EvmErr or the uncaught TrapErr: every exception
   they produce carries one of these two tags. Used to restrict the family summaries to the EvmErr outcome. *)
Definition trap_tag:mlstring:=strlit "TrapErr".
Fixpoint evm_only(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>bool_decide(e=evm_tag)||bool_decide(e=trap_tag)
| Dec _ _ _ b|While _ b=>evm_only allow b
| DecCall _ _ f _ b=>allow f && evm_only allow b
| Seq a b|If _ a b=>evm_only allow a && evm_only allow b
| Call c f _=>allow f && match c with Some(_,Some(_,(_,b)))=>evm_only allow b | _=>true end
| _=>true end.
Fixpoint raises_other(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag)||bool_decide(e=trap_tag))
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_other b
| Seq a b|If _ a b=>raises_other a || raises_other b
| Call(Some(_,Some(_,(_,b)))) _ _=>raises_other b
| _=>false end.
Definition other_risky:list funname:=map strlit
["rlp_fail"; "rlp_read_length"; "rlp_item"; "rlp_decode_fully"; "rlp_item_header"; "_rlp_validate_items_body";
"rlp_validate_items"; "rlp_item_total"; "rlp_list_count"; "rlp_item_total_unchecked"; "rlp_list_to_slices";
"rlp_bytes_to_word"; "rlp_check_uint_bytes"; "ssz_fail"; "precheck_host_ssz_header"; "decode_host_input";
"ssz_check_offsets"; "ssz_split_var_list"; "ssz_fixed_list_count"; "decode_payload"; "decode_requests";
"decode_bytes_list"; "decode_stateless_input"; "hdr_uint_field"; "hdr_word_field"; "hdr_u256_field";
"hdr_bytes_field"; "hdr_raw_field"; "decode_header"; "validate_headers"; "calculate_base_fee_per_gas";
"validate_header"; "mpt_fail"; "compact_to_nibbles"; "_resolve_step"; "_decode_step";
"_decode_witness_node_body"; "_decode_witness_node_mpt"; "_decode_witness_node"; "decode_witness_to_mpt";
"trie_walk"; "trie_lookup"; "mpt_from_witness"; "mpt_get"; "_split_extension"; "_mpt_insert_node";
"_collapse_branch"; "_delete_ext_finish"; "_mpt_delete_node_body"; "_mpt_delete_node"; "mpt_set";
"_node_rlp_finish"; "_node_rlp_fill"; "node_rlp"; "node_ref_len"; "node_hash_cached"; "node_write_ref";
"node_hash"; "mpt_root"; "build_mpt_indexed"; "decode_account_from_leaf"; "tx_scalar_item"; "tx_scalar_u256";
"tx_scalar_word"; "tx_bytes_item"; "tx_fixed_bytes"; "tx_to_item"; "tx_list_item"; "decode_access_list";
"decode_blob_hashes"; "decode_authorizations"; "decode_transaction_rlp"; "decode_transaction"; "tx_chain_id";
"signature_recovery_parameters"; "recover_transaction_public_key"; "recover_sender";
"recover_sender_with_chain_id"; "validate_transaction"; "state_init"; "ws_account_leaf";
"ws_get_account_optional"; "ws_storage_root_of"; "ws_storage_trie"; "ws_get_storage"; "ws_get_code";
"ws_account_has_storage"; "get_pre_state_account_optional"; "get_pre_state_account"; "get_account_optional";
"get_account"; "get_code"; "get_storage"; "get_storage_original"; "account_exists"; "account_has_storage";
"account_deployable"; "account_exists_and_is_empty"; "is_account_alive"; "set_storage";
"clear_account_preserving_balance"; "move_ether"; "create_ether"; "set_account_balance"; "increment_nonce";
"set_code"; "get_pre_tx_account"; "get_pre_tx_storage"; "idx_start_account"; "idx_start_storage";
"update_builder_from_tx"; "incorporate_tx_into_block"; "validate_block_access_list_gas_limit"; "op_sload";
"op_sstore"; "op_balance"; "ext_code_of"; "op_extcodesize"; "op_extcodecopy"; "op_extcodehash";
"op_selfbalance"; "op_blockhash"; "op_selfdestruct"; "calculate_delegation_cost";
"validate_authorization_checks"; "set_delegation"; "prepare_dispatch"; "op_dispatch"; "frame_prologue";
"frame_start"; "finish_child"; "run_frames"; "start_child"; "depth0_prepare"; "process_message";
"create_finish"; "process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call";
"op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call"; "run_precompile";
"extract_deposit_data"; "cache_get_root"; "compute_state_root"; "payload_header"; "is_valid_versioned_hashes";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "check_transaction";
"process_transaction"; "process_withdrawals"; "process_general_purpose_requests"; "execute_block";
"run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6";
"attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition evm_only_fn(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))other_risky).




Local Opaque evaluate guest_table.




(* A family body evaluated from its entry raises, if at all, EvmErr or TrapErr. *)
End Qzfc7.

Module RunInvCont.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz19e Qz2b8 Qz431.
Import Qzfc7 Qzef4 Qz31f RunInv Qz944.
Open Scope N_scope.
(* A generic invariant along evaluation: a state predicate P that depends only on memory and globals
   is preserved by a run of p from a state reached outside family W, provided every leaf statement
   preserves it (a local contract at the reached node) and every call into W preserves it from the
   callee entry to the callee's final state (a family summary). Composite statements and non-family
   calls are handled by the induction. *)
(* Continuing results: everything but Error, TimeOut, FinalFFI and the never-caught TrapErr. *)
Definition cont_r {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue \/(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>trap_tag).
Definition fam_ok {a}(r:option(result a)):=(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>trap_tag).


Ltac ncont C:=let H:=fresh in let v:=fresh in destruct C as[H|[H|[H|[(v & H)|(tg & v & H & _)]]]];discriminate H.








Section RunInvCont.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->cont_r r ->P t.
Hypothesis HTag:forall o f args s dst label key h,reached_av W root start(panLang.Call o f args)s ->o=Some(dst,Some(label,(key,h))) ->label<>trap_tag.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->calls_here p f args ->
entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->P z.


End RunInvCont.
End RunInvCont.

Module Qzfc9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2a0 Qz4c Qz4d.
Import Qzf9d Qzfaa.
Import Qzdb Qzfab Qzfb9 Qzfb8 Qz464 Qz51 Qzee1 Qz2b7 Qz7f.
Local Opaque evaluate guest_table.
(* extend_memory_cost2 quotes a two-region expansion by temporarily raising the frame's memory length
   [ev+32] between its two cost1 quotes and restoring it before every return. A normal return
   therefore leaves memory and globals exactly as at entry. *)
Lemma store_cell {F}(s t:state 64 F) ae ve a:evaluate(panLang.Store ae ve,s)=(None,t) ->eval s ae=Some(ValWord a) ->
(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->
globals t=globals s /\locals t=locals s /\code t=code s /\exists w,eval s ve=Some(ValWord w) /\memory t a=Word w /\forall b,b<>a ->memory t b=memory s b.
Proof.
intros E A V;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E.
destruct(eval s ve)as[v|]eqn:Ve in E;[|discriminate E];destruct(V v Ve)as(w & ->);cbn[ValWord] in E.
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in E;[|discriminate E];injection E as <-.
cbn[globals locals code memory set_memory];split;[reflexivity|split;[reflexivity|split;[reflexivity|exists w;split;[exact Ve|split]]]].
- exact(store_one _ _ _ _ _ Sm).
- intros b N;refine(misses_words_sound _ _ _ _ _ _ _ Sm);cbn[flatten ValWord misses_words];split;[exact N|exact Logic.I].
Qed.
Lemma ret_guard {F}(s t:state 64 F) g e1 e2 rv:evaluate(Seq(If g(panLang.Return e1)panLang.Skip)(panLang.Return e2),s)=(Some(panSem.Return rv),t) ->
memory t=memory s /\globals t=globals s.
Proof. intro R;destruct(guarded_returns s t g(panLang.Return e1)(panLang.Return e2)rv eq_refl R)as(w & _ & B);destruct(bool_decide _)in B;exact(ret_state _ _ _ _ B). Qed.
Theorem cost2_keep {F}(e t:state 64 F) ev len rv:code e=guest_table ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->
gas_cell e ev 32=panSem.Word len ->
evaluate(function_body guestFn_extend_memory_cost2,e)=(Some(panSem.Return rv),t) ->memory t=memory e /\globals t=globals e.
Proof.
intros C Ev Cell Run.
assert(Rd:@read_env F(arithmetic_reader 8))by exact(arithmetic_reader_sound 8).
assert(R1:arithmetic_reader 8(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & ->).
rewrite C in Look.
pose proof(Rd _ R1 vs pc ls rt Look _ _ _(C:code(set_locals ls(dec_clock e))=guest_table)Body)as MG1;unfold memory_globals in MG1;injection MG1 as M1 G1.
enough(K:memory u=memory e /\globals u=globals e)by(unfold leave_local;cbn[memory globals set_locals];exact K).
lazymatch type of Tail with evaluate(_,?st)=_=>set(m1:=st)in Tail end.
assert(Mm1:memory m1=memory e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite M1;reflexivity).
assert(Gm1:globals m1=globals e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite G1;reflexivity).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact C).
clearbody m1.
lazymatch type of Tail with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(guarded_returns st tt g ea lb rv eq_refl Tail)as(w & _ & B)end.
destruct(bool_decide _)in B;[|destruct(ret_state _ _ _ _ B)as(Mu & Gu);rewrite Mu,Gu;exact(conj Mm1 Gm1)].
destruct(returned_decl _ _ _ _ _ _ _ B)as(sv & u2 & Read & B2 & ->).
cbn[memory globals set_locals].
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite Gm1;exact Ev).
pose proof(ev_load m1 ev 32 sv len Ev1 Read ltac:(unfold gas_cell;rewrite Mm1;exact Cell))as ->.
lazymatch type of B2 with evaluate(_,?st)=_=>set(en:=st)in B2 end.
assert(Ven:FLOOKUP(locals en)(strlit "saved")=Some(ValWord len))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gen:globals en=globals e)by(unfold en;cbn[globals set_var set_locals];exact Gm1).
assert(Men:memory en=memory e)by(unfold en;cbn[memory set_var set_locals];exact Mm1).
assert(Cen:code en=guest_table)by(unfold en;cbn[code set_var set_locals];exact Cm1).
clearbody en.
lazymatch type of B2 with evaluate(Seq ?st _,_)=_=>destruct(returning_sequence st _ _ _ _ eq_refl B2)as(v1 & First & After)end.
destruct(store_cell _ _ _ _ _ First(gas_address_eval en(strlit "ev")ev 32 ltac:(rewrite Gen;exact Ev))
(fun v H=>scalar_eval en(Op asm.Add [Var Local(strlit "saved");RField 1(Var Local(strlit "a"))])v eq_refl H))as(Gv1 & Lv1 & Cv1 & w1 & _ & _ & Mv1).
destruct(returned_bind_state _ _ _ _ _ _ _ _ After)as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & u3 & Args2 & Look2 & Body2 & Tail2 & ->).
rewrite Cv1,Cen in Look2.
assert(Cv1':code v1=guest_table)by(rewrite Cv1;exact Cen).
pose proof(Rd _ R1 vs2 pc2 ls2 rt2 Look2 _ _ _(Cv1':code(set_locals ls2(dec_clock v1))=guest_table)Body2)as MG2;unfold memory_globals in MG2;injection MG2 as M2 G2.
cbn[memory globals set_locals].
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(m2:=st)in Tail2 end.
assert(Mm2:memory m2=memory v1)by(unfold m2;cbn[memory set_var set_locals];rewrite M2;reflexivity).
assert(Gm2:globals m2=globals e)by(unfold m2;cbn[globals set_var set_locals];rewrite G2;cbn[globals set_locals dec_clock set_clock];rewrite Gv1;exact Gen).
assert(Vm2:eval m2(Var Local(strlit "saved"))=Some(ValWord len)).
{ unfold m2;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|rewrite Lv1;exact Ven]. }
clearbody m2.
lazymatch type of Tail2 with evaluate(Seq ?st _,_)=_=>destruct(returning_sequence st _ _ _ _ eq_refl Tail2)as(v2 & Second & Last)end.
destruct(store_cell _ _ _ _ _ Second(gas_address_eval m2(strlit "ev")ev 32 ltac:(rewrite Gm2;exact Ev))
(fun v H=>ltac:(rewrite Vm2 in H;injection H as <-;exists len;reflexivity)))as(Gv2 & _ & _ & w2 & Vw2 & At2 & Mv2).
rewrite Vm2 in Vw2;injection Vw2 as <-.
destruct(ret_guard _ _ _ _ _ _ Last)as(Mu3 & Gu3).
unfold leave_local;cbn[memory globals set_locals];rewrite Mu3,Gu3,Gv2,Gm2;split;[|reflexivity].
apply functional_extensionality;intro b.
destruct(decide(b=(ev+n2w 32)%w))as[->|N].
- rewrite At2;unfold gas_cell in Cell;rewrite Cell;reflexivity.
- rewrite(Mv2 b N),Mm2,(Mv1 b N),Men;reflexivity.
Qed.
Import Qz7e Qzfc4 RunInvCont Qzfc7 Qz944.
Example cost2_tags:evm_quiet_fn(strlit "extend_memory_cost2")=true /\evm_only_fn(strlit "extend_memory_cost2")=true.
Proof. split;vm_compute;reflexivity. Qed.
(* The extend_memory_cost2 family summary under the continuing contract. *)
End Qzfc9.

Module HandlerCont.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qz2f4 RunInv RunInvCont Qzfc7 Qz944 Qzfc4 Qzfc6 Qz4f8 Qzedb Qzed7 Qz4ac.
(* The handler step under the continuing-result contract of DispatchFrames: run_comp is carried
   through a handler run whose result continues (anything but Error, TimeOut, FFI and the never-caught
   TrapErr). The stack_push family summary covers both continuing outcomes: a normal return
   (sp_family) and the EvmErr overflow exception (caught_stack_push leaves memory and globals). *)
Definition trap_handler(p:prog 64):bool:=match p with panLang.Call(Some(_,Some(label,_)))_ _=>bool_decide(label=trap_tag) |_=>false end.






(* The stack_push family summary at a call site, from the frame layout at the caller. *)


Section HandlerCont.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis HX:excludes_site trap_handler(fun _=>true)root=true.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->run_comp ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->run_comp ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->run_comp ev rec u ->run_comp ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "extend_memory")args ->
entry_call s(strlit "extend_memory")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->run_comp ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "stack_push")args ->
entry_call s(strlit "stack_push")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->run_comp ev rec z.


End HandlerCont.
End HandlerCont.

Module HandlerFam3.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qz2f4 RunInv RunInvCont Qzfc7 Qzfc4 HandlerCont Qzfc9 Qzedb Qz4ac Qzfac.
(* The handler step over the three writer families of the frame-memory companion: extend_memory,
   stack_push and extend_memory_cost2 (whose transient [ev+32] write is restored before it returns).
   What remains: the caller-side layouts at extend_memory and stack_push calls, the leaf contract and
   the global-return contract at nodes reached without entering these families. *)
Definition hw3(f:funname):bool:=hw f||bool_decide(f=strlit "extend_memory_cost2").
Section HandlerFam3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis HX:excludes_site trap_handler(fun _=>true)root=true.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis LeafC:forall q u r t,reached_av hw3 root start q u ->is_leaf q=true ->run_comp ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->run_comp ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw3 root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->run_comp ev rec u ->run_comp ev rec t.
Hypothesis SiteEm:forall p s args b ls rt,reached_av hw3 root start p s ->calls_here p(strlit "extend_memory")args ->
entry_call s(strlit "extend_memory")args b ls rt ->run_comp ev rec s ->
aligned_request(set_locals ls(dec_clock s)) /\scratch_order(w2n rec)(globals s).
Hypothesis SiteSp:forall p s args b ls rt,reached_av hw3 root start p s ->calls_here p(strlit "stack_push")args ->
entry_call s(strlit "stack_push")args b ls rt ->run_comp ev rec s ->
mapped s /\placed_stack s ev /\scratch_order(w2n rec)(globals s).


End HandlerFam3.
End HandlerFam3.

Module Qzfcc.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qz942 Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfc1 Qzfc0 Qzfc2 Qzfc3 RunInv RunInvCont Qzfc4 HandlerFam3 Qzfc5.
(* The leaf and global-return contracts of the handler step, at nodes reached from a handler root
   without entering extend_memory, stack_push or extend_memory_cost2. ev+k stores are classified
   syntactically (frame fields, stack fields), set_retdata's stores by its entry invariant, leaves
   keep the protected globals ev, cur_cont, frame_mem_ptr, and raw (non ev+k) stores are a
   residual obligation. *)
Definition pkey(k:mlstring):bool:=bool_decide(k=strlit "ev")||bool_decide(k=strlit "cur_cont")||bool_decide(k=strlit "frame_mem_ptr").
Definition ege_all(p:prog 64):bool:=keeps_key(strlit "ev")(fun _=>false)p && keeps_key(strlit "cur_cont")(fun _=>false)p &&
keeps_key(strlit "frame_mem_ptr")(fun _=>false)p.
Definition gmark(p:prog 64):bool:=(is_leaf p && negb(ege_all p && checked_writes p))||
match p with panLang.Call(Some(Some(Global,k),_))_ _=>pkey k |_=>false end.
Definition lmark(p:prog 64):bool:=field_mark p||smark p||gmark p.


Definition w4(f:funname):bool:=hw3 f||bool_decide(f=strlit "set_retdata").
Fixpoint callees_l(p:prog 64):list funname:=match p with panLang.Call o f _=>f::(match o with Some(_,Some(_,(_,h)))=>callees_l h|_=>[] end)
| panLang.DecCall _ _ f _ b=>f::callees_l b
| panLang.Seq a b|panLang.If _ a b=>callees_l a++callees_l b | panLang.While _ a|panLang.Dec _ _ _ a=>callees_l a | _=>[] end.
Definition memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition bad0:=Eval vm_compute in map fst(filter(fun it=>negb(w4(fst it)||excludes_site lmark(fun _=>true)(fst(snd(snd it)))))(functions guestAst)).
Definition up(d:list funname):list funname:=map fst(filter(fun it=>memb(fst it)d||(negb(w4(fst it))&&existsb(fun g=>memb g d)(callees_l(fst(snd(snd it))))))(functions guestAst)).
Definition dset:=Eval vm_compute in Nat.iter 40 up bad0.
Definition lallow(f:funname):bool:=negb(memb f dset).












(* Av-exclusion with an allowed-callee set. *)
Section AvMarkA.
Context(mark:prog 64->bool)(allow W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))(functions guestAst)=true.
Lemma avma_list(fs:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body sh:
forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof.
intros T G E A;rewrite FLOOKUP_FUPDATE_LIST in G;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate G];injection G as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;rewrite forallb_forall in T;specialize(T _ H).
cbn [fst snd] in T;rewrite E,A in T;exact T.
Qed.
Lemma avma_body f ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof. exact(avma_list(functions guestAst)f ps body sh Tab). Qed.
Local Opaque guest_table.
Lemma avma_entry {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->W f=false ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros C(vs & _ & L & _)E A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(avma_body f ps body sh D E A).
Qed.
Lemma avma_step {F} p(s:state 64 F) q u:code s=guest_table ->child_run p s q u ->~enters_family W p s q u ->
excludes_site mark allow p=true ->excludes_site mark allow q=true.
Proof.
intros C Step NE;destruct Step;cbn [excludes_site];intros Q;repeat rewrite andb_true_iff in Q;
try solve[tauto|destruct(negb _);tauto].
- destruct(W f)eqn:Ef.
+ destruct kind as[[dst[[tag[k h]]|]]|];
try(exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Logic.I]]]]).
destruct(classic(body=h))as[->|Ne];[repeat rewrite andb_true_iff in Q;tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+ assert(Af:allow f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];repeat rewrite andb_true_iff in Q;tauto).
exact(avma_entry s f args body ls rt C H Ef Af).
- destruct(W f)eqn:Ef.
+ destruct(classic(body=q))as[->|Ne];[tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+ exact(avma_entry s f args body ls rt C H Ef ltac:(tauto)).
Qed.
Theorem avma_reach {F} root(start:state 64 F) q u:code start=guest_table ->excludes_site mark allow root=true ->
reached_av W root start q u ->mark q=false.
Proof.
intros C Root R;assert(Q:excludes_site mark allow q=true).
{ induction R;[exact Root|eapply avma_step;[exact(path_code _ _ C _ _(av_reached _ _ _ _ _ R))|exact H|exact H0|exact IHR]]. }
destruct q;cbn [excludes_site] in Q;apply andb_true_iff in Q as[Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End AvMarkA.
(* Splitting an av-reach by a further family W': either it also avoids W', or it lies inside a W'
   call made at a node reached avoiding W. *)






Section LeafSitesSec.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Root:excludes_site lmark lallow root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis ResRaw:forall de dv u dst v,reached_av hw3 root start(panLang.Store de dv)u ->ev_offset de=None ->run_comp ev rec u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->forall a,comp_cell ev a ->misses_words a dst(flatten v).
Hypothesis ResByte:forall de dv u dst,reached_av hw3 root start(StoreByte de dv)u ->run_comp ev rec u ->
eval u de=Some(ValWord dst) ->forall a,comp_cell ev a ->a<>byte_align dst.
(* What the syntactic classification gives at a node reached avoiding the three families. *)






End LeafSitesSec.
End Qzfcc.

Module Qzfcd.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474.
Import Parameters.
Import alignment.
(* start_child ending in EvmErr: the exception comes from the prelude or the depth guard, before
   frame_open (EvmErr-free) and after_open (quiet), so the frame stack is unchanged. *)
Definition sc_guard_cond:exp 64:=panLang.Cmp Lower(panLang.Const(n2w 1024))(panLang.Load One(increment(strlit "cm")(n2w 128))).
Definition sc_open:prog 64:=panLang.Call(Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Example start_child_exn_shape:function_body guestFn_start_child=
Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open)))).
Proof. vm_compute;reflexivity. Qed.
Lemma seq_cases {F} a b(s t:state 64 F) r:evaluate(Seq a b,s)=(r,t) ->
(exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as <- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma guard_effect {F} g eid x(u t:state 64 F) r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->memory t=memory u /\globals t=globals u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
try(rewrite evaluate_eqn;cbn [evaluate_body]);repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
intros E;injection E as _ <-;split;reflexivity.
Qed.
Import Qzeed Qzee9 Qz440 Qz444.


Theorem marked_start_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) x base oev ocont rec0 ev0:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->mapped s ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->
marked_placement t base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & _).
destruct frame_start_fragment as(_ & _ & _ & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);destruct(reached_global_shape root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s |+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=guest_table)by exact C.
assert(Inv:forall u r,evaluate(child_prelude,s0)=(r,u) ->heap_resumes r ->
marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u)).
{ intros u1 r A Hr;split;[exact(proj1(marked_prog_placement child_prelude s0 s0 u1 child_prelude r base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))Order)A))|].
exact(cap_run child_prelude s0 u1(w2n rec0)r C1 Xp Lp prelude_direct Order A Hr). }
assert(Fin:marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u)).
{ destruct(seq_cases _ _ _ _ _ B)as[(r' & Er & A)|(u1 & A & B2)].
- injection Er as <-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1 & O1).
destruct(seq_cases _ _ _ _ _ B2)as[(r' & _ & G)|(u2 & G & B3)].
+ destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
split;[exact(placement_same_marked u1 u _ _ _ _ _ Mg Gg P1)|unfold scratch_order in *;rewrite Gg;exact O1].
+ exfalso;destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
assert(Cu2:code u2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(seq_cases _ _ _ _ _ B3)as[(r' & _ & Sk)|(u3 & Sk & B4)].
* rewrite evaluate_eqn in Sk;discriminate Sk.
* rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(seq_cases _ _ _ _ _ B4)as[(r' & Eq & Op)|(u4 & Op & Af)].
-- injection Eq as <-.
exact(evm_free_sound(sc_open,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(after_open_quiet u4 u x Cu4 Af). }
destruct Fin as(Pu & Ou);split;[refine(placement_same_marked u _ _ _ _ _ _ _ _ Pu);reflexivity|exact Ou].
Qed.
End Qzfcd.

Module Qzfce.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4 Qz2f4.
Import list.
Import alist.
Open Scope N_scope.
(* Writer families. A run's stores split into those reached without entering a family call,
   and those inside the run of a reached family call. A family summary (all stores of the call
   miss a given address under a region premise at the call site) then discharges the second
   kind, so residual_low and residual_marked reduce to the stores outside family calls plus
   the region premises at the family call sites. *)
Import Qzef4 Qzee9 Qz440 Qz441 Qz4ac Qz444 Qz2f4 Qz942 Qz1a3 Qzeeb Qzeea Qz941.
Import Qzee7 Qz2f5.
Open Scope N_scope.
(* scratch_order cap at every reached observer site of a lexically releasing, neutral-only
   root, for observers that never occur inside arena writers. Generalizes cap_reached_order
   (scratch_mark observers) to any observer. *)
Theorem obs_reached_order {F} root(en s:state 64 F) cap(obs:prog 64->bool) p:
forallb(excluded_entry obs arena_family)(functions guestAst)=true ->code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->reached root en p s ->obs p=true ->scratch_order cap(globals s).
Proof.
intros Tab C Ex Lv Sf Init Path Mark.
assert(Prior:before_cap_marks root en cap 0).
{ intros st sh tail Visit _;exact(cap_reached_order root en st cap _ C Ex Lv Sf Init Visit ltac:(cbn [cap_observer];apply bool_decide_spec;reflexivity)). }
assert(Track:(directly_safe p /\scratch_order cap(globals s)) \/excludes_site obs arena_family p=true).
{ clear Mark;induction Path.
- left;split;[exact Sf|exact Init].
- pose proof(path_code _ _ C _ _ Path)as Cs.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H Cs Safe)as[Child|Writer].
* left;split;[exact Child|exact(cap_child_order root en C Ex Lv cap 0 Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body obs arena_family Tab _ _ _ _ _ _ Cs Enter(arena_writer_allowed f In)).
+ right;exact(exclusion_step obs arena_family Tab _ _ _ _ Cs H Closed). }
destruct Track as[(_ & V)|X];[exact V|].
pose proof(excluded_reach _ _ Tab p s p s(path_code _ _ C _ _ Path)X(reached_root _ _));congruence.
Qed.
(* The marked residual of a neutral callee whose reach may enter family calls: the family
   summaries are needed only under scratch_order at the family call, which is transported
   from the caller's scratch_order along the callee run. *)
Theorem callee_family_marked {F} W(p:prog 64)(st:state 64 F) f args pc ls rt rec:
code st=guest_table ->(forall g,W g=true ->neutral g=true) ->forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true ->
neutral f=true ->calls_here p f args ->entry_call st f args pc ls rt ->
excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals st) ->
residual_marked_av W pc(set_locals ls(dec_clock st)) ->
(forall p' s' g args' q ls' rt',reached_av W pc(set_locals ls(dec_clock st))p' s' ->W g=true ->calls_here p' g args' ->
entry_call s' g args' q ls' rt' ->forall ev c,FLOOKUP(globals s')(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratch_order(w2n rec)(globals s') ->marked_cells rec ev c ->table_writes_separate q(set_locals ls'(dec_clock s'))c) ->
residual_marked pc(set_locals ls(dec_clock st)).
Proof.
intros C Wn Tab N Here Entry Xc Lc Sf Cc O ResAv Sum.
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by exact C.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(family_residual_marked W pc _ Ce Wn ResAv).
intros p' s' g args' q ls' rt' Ap Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(av_reached W _ _ _ _ Ap)as R'.
destruct(neutral_reached_globals st f args pc ls rt _ s' C N Entry R')as(_ & Gc).
rewrite Gc,Cc in Cc';injection Cc' as <-.
assert(Path:reached p st p' s')by exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)R').
assert(Mark:w_call W p'=true).
{ destruct p';cbn [calls_here] in Here';try contradiction;destruct Here' as[-> _];exact Wg. }
pose proof(obs_reached_order p st s'(w2n rec)(w_call W)p' Tab C Xc Lc Sf O Path Mark)as O'.
exact(Sum p' s' g args' q ls' rt' Ap Wg Here' Entry' ev c Ev(eq_trans Gc Cc)Fr B O' Mc).
Qed.
(* Option (b) interface: family summaries needed only under the frame guard and scratch_order
   of the current frame at the family call. *)
Definition marked_sum {F} W root(start:state 64 F):=forall p s g args q ls rt,reached_av W root start p s ->W g=true ->
calls_here p g args ->entry_call s g args q ls rt ->forall rec ev c,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratch_order(w2n rec)(globals s) ->marked_cells rec ev c ->table_writes_separate q(set_locals ls(dec_clock s))c.
Section Points.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=guest_table.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis Sum:marked_sum W root start.
(* A frame-neutral, lexically releasing fragment reached outside family calls. *)
Theorem fragment_marked p s rec:reached_av W root start p s ->frame_neutral p=true ->
excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals s) ->residual_marked p s.
Proof.
intros Ap Fn Xs Lv Sf Cc O.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ Ap))as Cs.
destruct neutral_frame_globals as(_ & Gcc);unfold frame_neutral in Fn;apply Bool.andb_true_iff in Fn as(_ & Kcc).
apply(family_residual_marked W p s Cs Wn(residual_marked_av_at W root start p s ResA Ap)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(av_reached _ _ _ _ _ Ap')as R'.
assert(Cs':FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc p s p' s' Cs Kcc R'));exact Cc. }
rewrite Cs' in Cc';injection Cc' as <-.
assert(Mark:w_call W p'=true)by(destruct p';cbn [calls_here] in Here';try contradiction;destruct Here' as[-> _];exact Wg).
exact(Sum p' s' g args' q ls' rt'(av_trans W root start p s p' s' Ap Ap')Wg Here' Entry' rec ev c Ev Cs' Fr B
(obs_reached_order p s s'(w2n rec)(w_call W)p' Tab Cs Xs Lv Sf O R' Mark)Mc).
Qed.
(* A neutral callee outside the family, called from a reached-outside-family node. *)


(* A family call made directly from a reached-outside-family node: the summary itself. *)
Theorem w_call_marked p st f args pc ls rt rec:reached_av W root start p st ->W f=true ->
calls_here p f args ->entry_call st f args pc ls rt ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals st) ->
residual_marked pc(set_locals ls(dec_clock st)).
Proof.
intros Ap Wf Here Entry Cc O.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ Ap))as Cs.
pose proof(Wn f Wf)as N.
assert(S:forall rec' ev c,FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n rec'+104<=w2n ev ->marked_cells rec' ev c ->table_writes_separate pc(set_locals ls(dec_clock st))c).
{ intros rec' ev c Cc' Ev Fr B Mc;rewrite Cc in Cc';injection Cc' as <-.
exact(Sum p st f args pc ls rt Ap Wf Here Entry rec ev c Ev Cc Fr B O Mc). }
split.
- intros dst_e val_e u dst v rec' ev R _ _ Ev Cc' Fr B D V a Ma.
destruct(neutral_reached_globals st f args pc ls rt _ u Cs N Entry R)as(Ge & Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj1(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev R Ev Cc' Fr B D a Ma.
destruct(neutral_reached_globals st f args pc ls rt _ u Cs N Entry R)as(Ge & Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj2(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ R D).
Qed.
End Points.
End Qzfce.

Module SiteEm.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2f5 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfa6 Qzfac Qzfcc Qzfce Qz4ac Qz441 Qz440 Qz444 Qzee9 Qz942.
(* Caller-side layout at the writer-family calls of a handler run. An extend_memory entry reached
   from any root is inside a call to one of the direct extend_memory callers (cm_roots), whose quote
   paths make the request aligned; scratch_order(cap) holds at every family call site reached from a
   neutral root. *)
Definition em_allow(f:funname):bool:=negb(bool_decide(f=strlit "extend_memory")).
Definition cm_w2(f:funname):bool:=memb f cm_roots.
Example em_mark_table:forallb(fun it=>cm_w2(fst it)||negb(em_allow(fst it))||excludes_site expansion_mark em_allow(fst(snd(snd it))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma memb_in f l:memb f l=true ->In f l.
Proof. induction l as[|g l IH];cbn;[discriminate|intros H;apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H;left;exact H|right;exact(IH H)]]. Qed.
Theorem em_site_aligned {F} root(start e:state 64 F):code start=guest_table ->excludes_site expansion_mark em_allow root=true ->
reached root start expand_body e ->aligned_request e.
Proof.
intros C X R;destruct(family_split cm_w2 root start _ _ R)as[A|(body & e0 & Fc & In)].
- exfalso;pose proof(avma_reach expansion_mark em_allow cm_w2 em_mark_table root start _ _ C X A)as M.
assert(Mk:expansion_mark expand_body=true)by reflexivity;congruence.
- destruct Fc as(p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->).
pose proof(path_code _ _ C _ _(av_reached _ _ _ _ _ Ap))as Cs.
pose proof Entry as(vs & _ & L & _);unfold lookup_code in L;rewrite Cs in L.
destruct(FLOOKUP guest_table f)as[[ps[b sh]]|]eqn:Fn;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(cm_aligned_request f ps b sh _ e(memb_in f cm_roots Wf)Fn(Cs:code(set_locals ls(dec_clock s))=guest_table)In).
Qed.
End SiteEm.

Module Qzfd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzef5 Qzef4 PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 RunInvCont Qzfc7 Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8 Qzfb9 Qz2f4 Qzf9e.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The boundary invariant for the reached-site effect argument over the companion: operand-stack
   placement, the frame-memory companion and the scratch order, preserved by every stack effect. *)
Definition pcomp {F}(ev rec:word 64)(x:state 64 F):=placed_at ev x /\run_comp ev rec x /\scratch_order(w2n rec)(globals x).


















Definition bnd2(f:funname):bool:=stack_effect f||bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "extend_memory_cost2").
Lemma site_child {F} site f args(x:state 64 F) p ls rt:calls_here site f args ->entry_call x f args p ls rt ->
child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
Section CompWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.


End CompWriters.
(* The companion boundary invariant at every node reached from a root passing the effect check with
   boundary bnd2, without entering a bnd2 function or a reader. *)
End Qzfd0.

Module Qzfd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzef5 Qzef4 PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7 Qz944 Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8 Qzfb9 Qz2f4 Qzf9e.
Import Qzfcc SiteEm.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Shared heap writers on the effect boundary: a helper whose closure keeps the protected globals
   (ev, cur_cont, frame_mem_ptr, scratch_ptr) keeps the companion boundary invariant as soon as its
   stores miss the protected frame cells (a footprint premise at each call). *)


Definition hk_names:=map strlit["alloc";"memcpy";"u256_to_be32";"heap_release";"to_address_masked";"warm_after_charge";"keccak256";"buffer_read";
"stack_swap_positions";"warm_storage_key";"is_warm_storage_key";"charge_state_gas";"htab_set";"st_be64";"st_be32";"u256_div";"u256_sdiv";
"u256_mod";"u256_smod";"u256_addmod";"u256_mulmod";"log_append";"get_transient_storage";"set_transient_storage";"track_ancestor_access";
"calculate_blob_gas_price";"warm_address";"emit_transfer_log";"get_code";"acct_empty";"set_retdata";"credit_state_gas_refund";"acct_copy";
"modify_state_commit";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"compute_create2_contract_address"].
Definition hk(f:funname):bool:=memb f hk_names.


Definition hcell(ev a:word 64):Prop:=comp_cell ev a \/a=(ev+n2w 16)%w.






Section HeapWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis HeapRes:forall site f args(x:state 64 F) p ls rt,hk f=true ->calls_here site f args ->reached root start site x ->
pcomp ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.




End HeapWriters.
End Qzfd1.

Module Qzfd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzef5 Qzef4 PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7 Qz944 Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8 Qzfb9 Qz2f4 Qzf9e.
Import Qzfcc SiteEm Qzfd1.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The boundary invariant without the scratch pointer: operand-stack cells and frame_mem_ptr, the
   memory companion and the active frame. The scratch order is not carried across boundary calls
   (account readers move scratch_ptr through framed scratch use); it is re-established at each
   boundary call site from the reached scratch order, which restores the full placement there. *)
Definition stack_core {F}(x:state 64 F)(ev:word 64):=exists base sp cap fp,
gas_cell x ev 8=panSem.Word base /\gas_cell x ev 16=panSem.Word sp /\gas_cell x ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp.
Definition pcore {F}(ev rec:word 64)(x:state 64 F):=active_child x ev /\run_comp ev rec x /\stack_core x ev.










Definition acc_names:=map strlit["get_account";"get_storage";"ext_code_of";"is_account_alive";"account_deployable";"increment_nonce";
"calculate_delegation_cost";"get_account_optional";"get_storage_original";"set_storage";"move_ether";"account_has_storage"].




Definition hk4(f:funname):bool:=hk f||memb f acc_names.




Definition bnd4(f:funname):bool:=bnd2 f||hk4 f.
Section CoreWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F) p ls rt,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.




End CoreWriters.
End Qzfd2.

Module Qzfd3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qz464 Qzef5 Qzef4.
Import PlacedSites HandlerFam3 Qzfcc SiteEm Qzdef Qz2bf Qz2f4.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A stack_push call reached from a handler root without entering the companion families is also
   reached without entering a stack effect or an arithmetic reader: no stack_push call lies inside a
   stack-effect closure (vm) or inside a reader (readers never call stack_push). So the operand-stack
   placement of placed_at_sites holds there. *)












Definition ROj(j:nat)(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader j)p.
Lemma reader_entry {F}(i:nat) f(s:state 64 F) args body ls rt:code s=guest_table ->entry_call s f args body ls rt ->
arithmetic_reader(S i)f=true ->ROj i body=true.
Proof.
intros C(vs & _ & L & _)Q;cbn[arithmetic_reader]in Q.
destruct(FLOOKUP guest_table f)as[[args0[b rt0]]|]eqn:D in Q;[|discriminate Q].
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact Q.
Qed.






(* SiteSp's stack part at a handler stack_push call. *)
End Qzfd3.

Module Qzfd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz51 Qz52 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Import Qzed5 Qz1a2 Qz90.
Import Qzed6 Qzdff Qz466 Qz465 Qz6f Qz464 Qzef4 Qzef5.
(* The reached-site effect argument with an extra class of leaves (e.g. store leaves) whose
   preservation of the invariant at reached nodes is supplied by the caller. *)
Definition checked2(SLp:prog 64->bool)(allow:funname->bool):=invariant_check(fun q=>RO q||SLp q)(writes_or_reads allow).
Fixpoint effect_function2(SLp:prog 64->bool)(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP guest_table f with Some(_,(body,_))=>checked2 SLp(effect_function2 SLp boundary n)body|None=>false end end.
Local Opaque arithmetic_reader guest_table guestAst evaluate.
Section effect_sites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Variable SLp:prog 64->bool.
Hypothesis SLP:forall p,SLp p=true ->preserves_phrase root start P p.
Hypothesis SLnc:forall p(s:state 64 F) q u,SLp p=true ->~child_run p s q u.
Lemma lift_leaf2 p:RO p||SLp p=true ->preserves_phrase root start(Lift start P)p.
Proof using Type*.
intros Lf x r t At L E Flow;apply orb_true_iff in Lf as[Ro|Sl].
- apply(lift_same start P x t);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Ro x t r(path_code _ _(proj1 M)_ _ At)E)|exact L].
- pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Px:P x)by(apply(lift_get start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(SLP p Sl x r t At Px E Flow)as Pt.
exists t;split;[exact Pt|];pose proof(mapped_preserved _ _ _ _ E Mx)as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma inv2 n:forall site f args,writes_or_reads(effect_function2 SLp boundary n)f=true ->calls_here site f args ->
preserves_invocation root start(Lift start P)site f args.
Proof using Type*.
induction n as[|m IH];intros site f args Allowed Here x b ls rt r t At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx;
apply orb_true_iff in Allowed as[Read|Write].
1,3:destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;
apply(lift_same start P x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
all:destruct(boundary f)eqn:Bf.
1,3:assert(Px:P x)by(apply(lift_get start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]);
pose proof(writers site f args Bf Here x b ls rt r t At Px Enter E Flow)as Pt;
exists t;split;[exact Pt|];pose proof(mapped_preserved _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt;
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
- cbn[effect_function2]in Write;rewrite Bf in Write;discriminate Write.
- cbn[effect_function2]in Write;rewrite Bf in Write.
destruct(FLOOKUP guest_table f)as[[params[body sh]]|]eqn:Fn in Write;[|discriminate Write].
pose proof Enter as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lk)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
refine(invariant_check_sound root start(Lift start P)(lift_same start P)_ _ lift_leaf2 IH body Write _ r t Inside(lift_same start P x _ eq_refl L)E _).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Lemma lift_phrase2 n p:checked2 SLp(effect_function2 SLp boundary n)p=true ->preserves_phrase root start(Lift start P)p.
Proof using Type*. intro Check;exact(invariant_check_sound root start(Lift start P)(lift_same start P)_ _ lift_leaf2(inv2 n)p Check). Qed.
Definition ck2(n:nat)(q:prog 64):=checked2 SLp(effect_function2 SLp boundary n)q=true \/RO q=true.
Lemma ck_step2 n p(s:state 64 F) q u:checked2 SLp(effect_function2 SLp boundary n)p=true ->RO p=false ->SLp p=false ->child_run p s q u ->
~enters_family(eff_B boundary)p s q u ->reached root start p s ->Lift start P s ->(exists m,ck2 m q) /\Lift start P u.
Proof using Type*.
intros Ck Ro Sl Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked2 in Ck;destruct Edge;cbn[invariant_check]in Ck;rewrite Ro,Sl in Ck;cbn[orb]in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(lift_same start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(lift_phrase2 n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_call boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_call boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same start P _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(lift_same start P _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_bound boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_bound boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(lift_same start P _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(byte_flow_sound p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(lift_phrase2 n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(lift_same start P _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(lift_same start P u _ eq_refl(inv2 n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem effect_sites2 q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->
Lift start P x /\exists n,ck2 n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(lift_start start P Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(ro_step root start P transfer boundary writers M p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(SLp p)eqn:Sl;[exfalso;exact(SLnc p s q u Sl Edge)|].
destruct(ck_step2 n p s q u Ck Ro Sl Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites2_P q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(lift_get start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(effect_sites2 q x Ck0 Ps R))].
Qed.
End effect_sites2.
End Qzfd4.

Module CoreSites2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qzfc6 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7 Qz944 Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5.
Import alignment.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Direct-store handler roots: the effect check accepts store leaves and assignments to
   non-protected globals, whose preservation of pcore reduces to the store footprint at the reached
   store (StoreRes, the raw-store residual over the whole reach). *)
Definition SL(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true |Assign Global k _=>negb(pkey k) |_=>false end.






Section CoreSites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis StoreRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.


Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F) p ls rt,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.


End CoreSites2.
End CoreSites2.

Module CoreSites3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qzfc6 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7 Qz944 Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941.
Import alignment.
Import lemmas.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Direct-store handler roots with the ev+k stores checked syntactically: an ev+k store is a leaf only
   when its word range misses the protected cells ev+8..ev+48 and ev+232; raw stores (no syntactic
   ev offset) and byte stores keep their disjointness as explicit residuals. *)








Lemma hcell_offsets(ev a:word 64):hcell ev a ->exists j,a=(ev+n2w j)%w /\(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232).
Proof.
intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;tauto.
Qed.
Lemma hwords_miss(ev:word 64) j k ws:frame_record ev ->(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232) ->
(k+8*N.of_nat(length ws)<=8 \/(48<=k /\k+8*N.of_nat(length ws)<=232) \/(240<=k /\k+8*N.of_nat(length ws)<=280)) ->
misses_words(ev+n2w j)%w(ev+n2w k)%w ws.
Proof.
intros R J;destruct(frame_record_room ev R)as(Hi & Lo);change scratchEnd with 2965299200 in Hi.
revert k;induction ws as[|w ws IH];intros k Fit;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.


Section CoreSites3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis RawRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->ev_offset de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.


Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F) p ls rt,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.


End CoreSites3.
End CoreSites3.

Module Qzfd7.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Definition message_alloc_head (p:prog 64):=match p with
| Seq Skip (DecCall k _ f [Const n] _) => bool_decide(k=strlit "out") && bool_decide(f=strlit "alloc") && bool_decide(n=n2w 96)
| _ => false end.
Definition before_block_output:=outside_names(map strlit
["process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example block_output_dominates_messages:
forallb(cut_entry alloc_output_mark message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark message_alloc_head before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark message_alloc_head before_block_output message_wrapper=false /\
guest_sites alloc_output_mark Qz1d.entry_call=[output_init] /\
forallb(excluded_entry message_alloc_head Qz5da.writer_family)(functions guestAst)=true /\
output_tail_floor_check output_tail=true /\message_alloc_head message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Parameters.
Import Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz2f5 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431.
Open Scope N_scope.
Definition outside_block_callers:=outside_names(map strlit
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example block_output_name_checked:
forallb(Qz2f5.entry_ok (strlit "bo") outside_block_callers)(functions guestAst)=true /\
keeps_key(strlit "bo")outside_block_callers output_tail=true /\
excludes_site message_alloc_head Qz5da.writer_family allocate_output=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition clear_family f:=bool_decide(f=strlit "memzero") || bool_decide(f=strlit "trap_with").
Example clear_excludes_message:
forallb(excluded_entry message_alloc_head clear_family)(functions guestAst)=true /\
excludes_site message_alloc_head clear_family clear_output=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem block_record_at_observer {F} mark site (start en:state 64 F) lower :
(forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mark Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start site en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark) M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(q & s & K & At & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq allocate_output(Seq clear_output output_tail))s site en)in Path.
change(mark(Seq allocate_output(Seq clear_output output_tail))=false)in NoInit.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Writers _ _ _ _ (proj1 Ms) Xa R)as X;congruence. }
destruct(reach_first _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(excluded_reach _ _ T _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Ex Tail)as X;congruence. }
match goal with Run:evaluate(allocate_output,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space) end.
match goal with Run:evaluate(clear_output,_)=(None,_) |- _ =>
pose proof(clearing_block_globals _ _ bo (child_code _ _ _ _ (proj1 Ms) Edge) B
(proj1(proj2(proj2(proj2(proj2(proj2 Os)))))) ltac:(pose proof(w2n_lt(heap_next bo (n2w 88)));lia) Run)as G end.
pose proof(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Edge2)as Ct.
assert(Floor:pointer_property(above_floor(w2n bo+88))t).
{ exists(heap_next bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space (proj1(proj2 Oa)))]. }
destruct(observed_output_floor _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp & Heap & Lo).
exists bo,hp;split;[|exact(conj Heap Lo)].
rewrite(proj2(reached_keeps_key _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.

Theorem block_record_before_message {F} (start en:state 64 F) lower :
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start message_wrapper en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
apply(block_record_at_observer message_alloc_head message_wrapper start en lower).
destruct block_output_dominates_messages as(A & B & D & _ & F0 & _ & Hit).
destruct clear_excludes_message as(G & H);destruct block_output_name_checked as(_ & _ & X).
repeat split;assumption || reflexivity.
Qed.
End Qzfd7.

Module Qzfd8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Import Qz4b Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz97e Qz63b Qz6c5.
Definition decoder_header(p:prog 64):=match p with
|Dec _ _ _ (Dec _ _ _ (Seq (Call (Some(_,Some(_,(_,Call _ f [Const n])))) g _) _))=>
bool_decide(f=strlit "mpt_fail") && bool_decide(n=n2w 20) && bool_decide(g=strlit "rlp_decode_fully")
|_=>false end.
Definition decoder_name f:=bool_decide(f=strlit "decode_account_from_leaf").
Example checked_decoder_header:
forallb(declaration_origin decoder_header decoder_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent decoder_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\decoder_header decoder_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzfd8.

Module Qzfd9.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz9e3 Qz630 Qz3a5 Qz634 Qz5d9 Qz5db Qz19d.
Import Qzaea Qz436 Qz78e Qz5e2 Qz1a3.
Theorem wrapper_sponge_region {F}(start wrapper:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start message_wrapper wrapper ->
heap_ptr_at wrapper base ->
w2n sponge_frontier<=w2n base /\forall p st,reached message_wrapper wrapper p st ->
keccak_scratch_layout st sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry message_wrapper wrapper) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_wrapper_site first_initializer _ entry wrapper (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_wrapper_site sha_start _ a wrapper (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_wrapper_site sponge_start _ b wrapper (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
assert(Floor:allocated_through(w2n sponge_frontier)(globals wrapper)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier)(proj1 Mc) _ message_entry_observer
(proj2(proj2(proj2(proj2 nibble_key_checked)))) Marks Pure
(post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) message_wrapper wrapper T3 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Visit)as Ex.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Floor as(q & Q & Low & High);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
split;[exact Low|intros p st Visit].
exact(fixed_runtime_scratch_layout entry a b c M0 Base Mem Sha Sponge p st (reached_trans _ _ _ _ _ _ T3 Visit)).
Qed.
End Qzfd9.

Module Qzfda.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz3a5 Qz1 Qz39b Qz638 Qz46b Qz46c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Definition sponge_header(p:prog 64):=match p with
|Dec k One (Var Global g) (Seq _ _) =>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st")
|_=>false end.
Definition sponge_name f:=bool_decide(f=strlit "keccak256").
Example sponge_entry_checks:
forallb(declaration_origin sponge_header sponge_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent sponge_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\sponge_header hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Opaque hash_tail.
End Qzfda.

Module Qzfdb.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Definition nib_header(p:prog 64):=match p with
|Dec i One _ (Seq (While _ (Dec k One _ _)) (Seq (While _ _) _)) =>
bool_decide(i=strlit "i") && bool_decide(k=strlit "b0")
|_=>false end.
Definition nib_name f:=bool_decide(f=strlit "key_to_nibbles").
Example deploy_nibble_origin:
forallb(declaration_origin nib_header nib_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent nib_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\nib_header nib=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzfdb.

Module Qzfdc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz400 Qz5dc.
Import Qz78e Qz9cc.
Import Qz9cd Qz29d Qzfd7 Qz99b Qz46b Qz634 Qz5f9 Qz5da Qz40a Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz2f5 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431.
Local Opaque guestAst guest_table message_wrapper.
(* The block output record is allocated above the permanent sponge, so every observer of the
   block record sees sponge_frontier<=bo as well as bo+88<=heap_ptr. *)
Example output_record_floor_checks:
forallb(excluded_entry alloc_output_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry alloc_output_mark Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_output_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->alloc_output_mark(Seq a b)=false ->excludes_site alloc_output_mark early_calls a=true ->alloc_output_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 output_record_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem output_record_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
alloc_output_mark p=true ->reached Qz1d.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ alloc_output_mark (proj2 output_record_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
Theorem block_record_above_sponge {F} mark site (start en:state 64 F) lower :
(forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz5da.writer_family)(functions guestAst)=true /\
excludes_site mark Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start site en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark) M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(q & s & K & At & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
assert(Low:w2n sponge_frontier<=w2n bo).
{ destruct(output_record_permanent_floor start s output_init M Base eq_refl At)as(h & H & L & _).
rewrite(proj1 Ps)in H;injection H as <-;exact L. }
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq allocate_output(Seq clear_output output_tail))s site en)in Path.
change(mark(Seq allocate_output(Seq clear_output output_tail))=false)in NoInit.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Writers _ _ _ _ (proj1 Ms) Xa R)as X;congruence. }
destruct(reach_first _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(excluded_reach _ _ T _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Ex Tail)as X;congruence. }
match goal with Run:evaluate(allocate_output,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space) end.
match goal with Run:evaluate(clear_output,_)=(None,_) |- _ =>
pose proof(clearing_block_globals _ _ bo (child_code _ _ _ _ (proj1 Ms) Edge) B
(proj1(proj2(proj2(proj2(proj2(proj2 Os)))))) ltac:(pose proof(w2n_lt(heap_next bo (n2w 88)));lia) Run)as G end.
pose proof(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Edge2)as Ct.
assert(Floor:pointer_property(above_floor(w2n bo+88))t).
{ exists(heap_next bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space (proj1(proj2 Oa)))]. }
destruct(observed_output_floor _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp & Heap & Lo).
exists bo,hp;split;[|split;[exact Heap|split;[exact Low|exact Lo]]].
rewrite(proj2(reached_keeps_key _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qzfdc.

Module Qzfdd.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz433 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz9e3 Qz630 Qz3a5 Qz19d.
Import Qzaea Qz9e2 Qz99a Qz99b Qz46b Qzfdc Qz634 Qz6b7 Qzfd7 Qz5d9 Qz5db Qz62f Qz60f Qz34b Qz2f7 Qz5f9 Qz436 Qz5f Qz29d Qzc81 Qz4b Qz17 Qz19b Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz72 Qz1a3.
Local Opaque guestAst.
(* The nibble buffer and the attempt storage key are both allocated before the block output
   record: at the block record allocation the heap pointer is above buf+64 and key+64, and both
   globals stay fixed for the rest of the block. *)
Example output_workspace_checks:
List.forallb(excluded_entry alloc_output_mark before_database_calls)(functions guestAst)=true /\
keeps_key nibble_key after_mpt_calls output_init=true /\keeps_key sk_key after_init_name output_init=true /\
forallb(cut_entry tail_marker alloc_output_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker alloc_output_mark safe_before_init Qz1d.entry_call=true /\
before_cut tail_marker alloc_output_mark safe_before_init output_init=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma before_output_site {F} a b(s u:state 64 F):code s=guest_table ->
alloc_output_mark(Seq a b)=false ->excludes_site alloc_output_mark before_database_calls a=true ->
reached(Seq a b)s output_init u ->exists t,evaluate(a,s)=(None,t) /\reached b t output_init u.
Proof.
intros C Off Clean Path;assert(Mark:alloc_output_mark output_init=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 output_workspace_checks) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem output_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start output_init u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached output_init u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry output_init u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_output_site first_initializer _ entry u (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_output_site sha_start _ a u (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_output_site sponge_start _ b u (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_output_site mpt_ssz_start _ c u (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_output_site mpt_start _ d u (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ alloc_output_mark (proj2 output_record_floor_checks) Marks Writes Floor output_init u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) (proj1(proj2 output_workspace_checks)) Visit)).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Theorem output_storage_key {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start output_init u ->heap_ptr_at u base ->
exists key,w2n key+64<=w2n base /\forall p st,reached output_init u p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key).
Proof.
intros M Base Path Hp;destruct output_workspace_checks as(_ & _ & Keep & Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Path)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_storage_key start st M Base Reach)as(key & Buf & Floor).
destruct initialized_tail_checked as(_ & Checked & _ & _ & Stable & Table & _).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(observed_output_floor alloc_output_mark _ st u output_init (w2n key+64) (proj2 output_record_floor_checks) C Checked Floor Sub eq_refl)
as(hp & Heap & Lo & _).
unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
exists key;split;[exact Lo|intros p s Visit].
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) Keep Visit)).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ C Stable Sub));exact Buf.
Qed.
End Qzfdd.

Module Qzfde.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz50 Qz7e Qz3 Qz5 Qz19d Qz659 Qz65a Qz70 Qz1 Qz17 Qz2ff Qz46 Qz3e Qz31f.
Open Scope N_scope.
(* A word below a local buffer `out` survives a body that only stores at out+c (c<=88), never
   rebinds out, and calls functions whose actual reached runs keep the word. *)
Section OutFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,reached root start p st ->calls_here p f args ->allow f args=true ->
has_word st(strlit "out")o ->Qz7e.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Definition out_name:=strlit "out".
Fixpoint out_checked(p:prog 64):bool:=match p with
|Skip|panLang.Return _=>true
|Assign Local k _=>negb(bool_decide(k=out_name))
|Seq p q|If _ p q=>out_checked p && out_checked q
|Dec k _ _ b=>negb(bool_decide(k=out_name)) && out_checked b
|DecCall k _ f args b=>negb(bool_decide(k=out_name)) && allow f args && out_checked b
|Call None f args|Call(Some(None,None))f args=>allow f args
|Call(Some(Some(Local,k),None))f args=>negb(bool_decide(k=out_name)) && allow f args
|panLang.Store(Op asm.Add [Var Local k;Const c])_=>bool_decide(k=out_name) && (w2n c<=?88)
|_=>false end.
Lemma name_apart(k:mlstring):negb(bool_decide(k=out_name))=true ->k<>out_name.
Proof. intros K E;apply negb_true_iff in K;rewrite(proj2(bool_decide_spec(k=out_name)) E)in K;discriminate K. Qed.
Definition out_live(s:state 64 F):=has_word s out_name o /\memory s a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as <- <- end;split;[cbn [memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].




End OutFrame.
End Qzfde.

Module Qzfdf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz39b Qz659 Qz65a Qz464 Qz52 Qz50 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition writes_global (p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Lemma global_assignment_frame {F} root (start:state 64 F) frame p:writes_global p=true ->
normal_frame root start (fun s=>holds frame(memory s))p.
Proof.
destruct p;try discriminate 1;destruct v;try discriminate 1;intros _ s t r At E Good Live.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;exact Live.
Qed.
Section Effects.
Variable writer:funname->bool.
Fixpoint frame_call (fuel:nat)(f:funname):bool:=
writer f || bool_decide(f=strlit "trap_with") || arithmetic_reader 8 f ||
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>checked_frame_control writes_global(frame_call d)b|None=>false end end.
Lemma frame_call_sound {F} root (start:state 64 F) frame:
code start=guest_table ->let P:=fun u:state 64 F=>holds frame(memory u)in
returning_frame_calls root start P writer ->forall depth,returning_frame_calls root start P(frame_call depth).
Proof.
intros C P Writers depth;induction depth as[|d IH];intros f vs b ls rt Q L s t v At Run Before.
all:cbn [frame_call]in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[[W|Trap]|Pure]|Sub].
all:try solve[apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite trap_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exfalso;exact(trap_excludes_return s t v Run)].
all:try exact(Writers f vs b ls rt W L s t v At Run Before).
all:try solve[pose proof(arithmetic_reader_sound 8 f Pure vs b ls rt L s t _ (path_code _ _ C _ _ At) Run)as Eq;
injection Eq as Mem _;change(holds frame(memory t));rewrite Mem;exact Before].
- discriminate Sub.
- destruct(FLOOKUP guest_table f)as[[args [body sh]]|]eqn:Look in Sub;[|discriminate Sub].
unfold lookup_code in L;rewrite Look in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_normal_frame_control root start P C writes_global (frame_call d) IH
(global_assignment_frame root start frame) body Sub s t _ At Run Logic.I Before).
Qed.
End Effects.
Lemma checked_returning_heap_frame {F} root (start:state 64 F) frame writer depth body:
code start=guest_table ->returning_frame_calls root start (fun s=>holds frame(memory s)) writer ->
checked_frame_control writes_global(frame_call writer depth)body=true ->
forall s t rv,reached root start body s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Leaves Q s t rv At Run Live.
exact(checked_normal_frame_control root start (fun s=>holds frame(memory s)) C writes_global
_ (frame_call_sound writer root start frame C Leaves depth) (global_assignment_frame root start frame)
body Q s t _ At Run Logic.I Live).
Qed.
End Qzfdf.

Module Qzfe0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Definition tx_mark_key:=strlit "tx_frame_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition tx_capture k sh e:=match sh with One=>bool_decide(k=tx_mark_key) && operand_eq e output_scratch|_=>false end.
Definition tx_guard (e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=tx_mark_key) && bool_decide(w=n2w 0)|_=>false end.
Lemma tx_guard_eq e:tx_guard e=true ->e=nonzero_guard tx_mark_key.
Proof.
unfold tx_guard;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive tx_phase:=unseen|captured|guarded.
Definition capture_phase k sh e:=if tx_capture k sh e then captured else unseen.
Definition guard_phase phase e:=match phase with captured=>if tx_guard e then guarded else unseen|_=>unseen end.
Definition tx_checked_call phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=tx_mark_key) then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint tx_checked phase(p:prog 64):=match p with
|Dec k sh e q=>tx_checked(capture_phase k sh e)q
|If g a b=>tx_checked(guard_phase phase g)a &&tx_checked unseen b
|Seq a b=>tx_checked phase a &&tx_checked unseen b
|While _ q=>tx_checked unseen q
|DecCall _ _ f args q=>tx_checked_call phase f args &&tx_checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>tx_checked_call phase f args &&tx_checked unseen q
|panLang.Call _ f args=>tx_checked_call phase f args
|_=>true end.
Definition tx_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=tx_checked unseen(fst(snd(snd d))).
Example all_tx_releases_guarded:forallb tx_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma tx_check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz7e.entry_call s f args b ls sh ->tx_checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_tx_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Definition tx_observation {F} phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w,has_word s(strlit "out")out /\has_word s tx_mark_key w /\gas_cell s out 80=panSem.Word w /\(phase=guarded ->w<>n2w 0) end.
Lemma captured_observation {F} k sh e (s:state 64 F) v:
eval s e=Some v ->sh=shape_of v ->tx_observation(capture_phase k sh e)(set_var k v s).
Proof.
intros V Sh;unfold capture_phase;destruct(tx_capture k sh e) eqn:Q;[|exact I].
destruct sh;try discriminate Q;apply andb_true_iff in Q as (Key & ReadExpr);apply bool_decide_spec in Key;apply operand_identical in ReadExpr;subst k e.
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (out & O & Cell).
exists out,w;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
Qed.
Lemma tx_true_guard {F} phase g (s:state 64 F) w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
tx_observation phase s ->tx_observation(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On (out & mark & O & M & Cell & _).
unfold guard_phase;destruct(tx_guard g) eqn:Q;[|exact I]. apply tx_guard_eq in Q;subst g.
exists out,mark;split;[exact O|split;[exact M|split;[exact Cell|intros _ Z;subst mark]]].
cbn [nonzero_guard eval] in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem tx_release_phase {F} (start s:state 64 F) p:code start=guest_table ->reached Qz1d.entry_call start p s ->
exists phase,tx_checked phase p=true /\tx_observation phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (phase & Check & Ob);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [tx_checked] in Check.
+ exists(capture_phase x sh e);split;[exact Check|eapply captured_observation;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ apply andb_true_iff in Check as (A & B);destruct(negb _) eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(tx_true_guard _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(tx_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(tx_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
Theorem guarded_transaction_words {F} (start s:state 64 F) scratch frame:
code start=guest_table ->reached Qz1d.entry_call start(release_call(strlit "scratch_release")(scratch_operand transaction_pair))s ->
pair_words transaction_pair s scratch frame ->scratch<>n2w 0 /\exists out,has_word s(strlit "out")out /\gas_cell s out 80=panSem.Word scratch /\gas_cell s out 88=panSem.Word frame.
Proof.
intros C Site (M & out & O & Fm);destruct(tx_release_phase start s _ C Site) as (phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as (p & mark & P & K & Cell & NZ).
unfold has_word in M,O,P,K;change(FLOOKUP(locals s)tx_mark_key=Some(ValWord scratch)) in M;rewrite M in K;injection K as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out;auto].
Qed.
End Qzfe0.

Module Qzfe1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qz5f5 Qz46c Qz320 Qz46b Qzfe0 Qz5f2.
Definition tx_restore_site(p:prog 64):=match p with panLang.Call _ f [Var Local k]=>bool_decide(f=strlit "scratch_release" /\k=tx_mark_key)|_=>false end.
Definition tx_parent mark:=List.hd panLang.Skip(guest_sites(immediate_mark mark) Qz1d.entry_call).
Definition tx_pair_body:=tx_parent tx_restore_site.
Definition tx_guard_body:=tx_parent(immediate_mark tx_restore_site).
Definition tx_next_body:=tx_parent(immediate_mark(immediate_mark tx_restore_site)).
Definition tx_capture_body:=tx_parent(immediate_mark(immediate_mark(immediate_mark tx_restore_site))).
Definition tx_merge_body:=tx_parent(immediate_mark(immediate_mark(immediate_mark(immediate_mark tx_restore_site)))).
Import Qz3a5 Qz46a Qz1a2 Qz9d8.
Example transaction_restore_ancestry:
sole_parent tx_restore_site tx_pair_body /\sole_parent(immediate_mark tx_restore_site)tx_guard_body /\
sole_parent(immediate_mark(immediate_mark tx_restore_site))tx_next_body /\
sole_parent(immediate_mark(immediate_mark(immediate_mark tx_restore_site)))tx_capture_body /\
sole_parent(immediate_mark(immediate_mark(immediate_mark(immediate_mark tx_restore_site))))tx_merge_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_restore_shapes:
tx_pair_body=Seq(scratch_restore transaction_pair)(frame_restore transaction_pair) /\
tx_guard_body=If(nonzero_guard tx_mark_key)tx_pair_body panLang.Skip /\
tx_next_body=Seq tx_guard_body (panLang.Return(panLang.Const(n2w 0))) /\
tx_capture_body=Dec tx_mark_key One Qzfe0.output_scratch tx_next_body /\
tx_merge_body=Seq system_incorporate_call tx_capture_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table tx_pair_body tx_guard_body tx_next_body tx_capture_body tx_merge_body.
Theorem transaction_restore_after_incorporation {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(scratch_restore transaction_pair)s ->
exists before capture mark,reached Qz1d.entry_call start tx_merge_body before /\
evaluate(system_incorporate_call,before)=(None,capture) /\
eval capture Qzfe0.output_scratch=Some mark /\s=set_var tx_mark_key mark capture.
Proof.
intros C At;destruct transaction_restore_ancestry as(A & B & D & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C At eq_refl)as(a & Ra & Ea).
destruct(recover_sole_parent _ _ _ _ _ B C Ra eq_refl)as(b & Rb & Eb).
destruct(recover_sole_parent _ _ _ _ _ D C Rb eq_refl)as(c & Rc & Ec).
destruct(recover_sole_parent _ _ _ _ _ E C Rc eq_refl)as(d & Rd & Ed).
destruct(recover_sole_parent _ _ _ _ _ G C Rd eq_refl)as(g & Rg & Eg).
destruct transaction_restore_shapes as(Pair & Guard & Tail & Capture & Merge).
rewrite Pair in Ea;destruct(seq_child_cases _ _ _ _ _ Ea)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
rewrite Guard in Eb;pose proof(branch_child_same_state _ _ _ _ _ _ Eb)as Same;subst a.
rewrite Tail in Ec;destruct(seq_child_cases _ _ _ _ _ Ec)as[(_ & ->)|(Bad & _)];[|rewrite Guard in Bad;discriminate Bad].
rewrite Capture in Ed;destruct(declaration_child_value _ _ _ _ _ _ Ed)as(v & Read & ->).
rewrite Merge in Eg;destruct(seq_child_cases _ _ _ _ _ Eg)as[(Bad & _)|(_ & Call)];[rewrite Capture in Bad;discriminate Bad|].
exists g,d,v;auto.
Qed.
End Qzfe1.

Module Qzfe2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qz5f5 Qz46c Qz320 Qz46b Qzfe0 Qz5f2.
Import Qz3a5 Qz5fa Qzfe1 Qz4d1 Qz19b Qz2f4 Qz34f Qz5f9 Qz5f8 Qz1c8.
Definition outside_transaction_entry(f:mlstring):=negb(existsb(fun k=>bool_decide(f=k))(map strlit ["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"])).
Definition tx_merge_marker(p:prog 64):=match p with Seq(panLang.Call _ f [])(Dec key _ _ _)=>bool_decide(f=strlit "incorporate_tx_into_block" /\key=tx_mark_key)|_=>false end.
Example system_out_excludes_transaction:
forallb(excluded_entry tx_merge_marker outside_transaction_entry)(functions guestAst)=true /\
excludes_site tx_merge_marker outside_transaction_entry system_out_tail=true /\
tx_merge_marker tx_merge_body=true /\system_route=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guest_sites guestAst guest_table system_route message_continuation tx_merge_body system_out_tail.
End Qzfe2.

Module Qzfe3.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Definition receipt_prefix:=before_mark tx_merge_marker message_continuation.
Example receipt_spine_checked:checked_spine tx_merge_marker outside_transaction_entry message_continuation=true.
Proof. vm_compute;reflexivity. Qed.
Definition receipt_pure_names:=map strlit ["min";"max";"fee_mul";"u256_sub";"htab_item"].
Definition receipt_reader f:=existsb(fun k=>bool_decide(f=k))receipt_pure_names.

Example receipt_readers_checked:forallb(arithmetic_reader 6)receipt_pure_names=true.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_read_env {F}:@read_env F receipt_reader.
Proof.
intros f R;apply(arithmetic_reader_sound 6);unfold receipt_reader in R;apply existsb_exists in R as(k & In & E).
apply bool_decide_spec in E;subst k;pose proof receipt_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition receipt_division f:=bool_decide(f=strlit "udiv_small5").
Definition division_routines f:=existsb(fun k=>bool_decide(f=k))(map strlit ["udiv_small5";"udiv";"udivmod";"trap_with"]).
Definition memory_store_site(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example division_has_no_guest_stores:forallb(excluded_entry memory_store_site division_routines)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition receipt_store(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition receipt_leaf(p:prog 64):=receipt_store p || arithmetic_read_only receipt_reader p.
Definition receipt_writers:=map strlit ["create_ether";"lst_new";"encode_receipt";"lst_push";"clear_account_preserving_balance"].
Definition receipt_mutator f:=existsb(fun k=>bool_decide(f=k))receipt_writers.
Definition receipt_callee f:=receipt_reader f ||(receipt_division f ||receipt_mutator f).
Example receipt_writes_checked:invariant_check receipt_leaf receipt_callee receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.


Theorem receipt_prefix_frame_from_sites {F}(s t:state 64 F) frame:code s=guest_table ->
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) ->
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_mutator f=true ->calls_here p f args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args) ->evaluate(receipt_prefix,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Stores Calls Run Initial;set(P:=fun st:state 64 F=>holds frame(memory st)).
assert(Safe:preserves_phrase receipt_prefix s P receipt_prefix).
{ refine(checked_sites_sound receipt_prefix s P _ receipt_leaf receipt_callee receipt_prefix receipt_writes_checked _ _).
- intros x y Eq;unfold P;rewrite(f_equal fst Eq:memory y=memory x);auto.
- intros p In Leaf u r v At Live E Flow.
unfold receipt_leaf in Leaf;destruct(receipt_store p)eqn:Store in Leaf.
+ exact(Stores p In Store u r v At Live E Flow).
+ change(arithmetic_read_only receipt_reader p=true)in Leaf.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf u v r (path_code _ _ C _ _ At) E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
- intros p f args In Allow Here;unfold receipt_callee in Allow;destruct(receipt_reader f)eqn:R in Allow.
+ intros u b ls rt r v At Live (vs & A & L & Tick) E Good.
pose proof(path_code _ _ C _ _ At)as Cu;rewrite Cu in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock u)) v r Cu E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
+ destruct(receipt_division f)eqn:Div in Allow;[|exact(Calls p f args In Allow Here)].
unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *;apply(holds_local frame (memory entry)(memory v));[|exact Live].
intros addr Owned;refine(run_memory_cell b entry addr Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end. }
exact(Safe s None t (reached_root _ _) Initial Run Logic.I).
Qed.
End Qzfe3.

Module Qzfe4.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63c Qz635.
Definition list_init_tail:=DecCall(strlit "p")One(strlit "alloc")[fresh_list_size] fresh_list_fields.
Lemma checked_list_init_all {F}:@record_prefix_all (strlit "l") 24 F list_init_tail.
Proof.
unfold list_init_tail,fresh_list_fields,function_body;cbn [guestFn_lst_new body].
apply record_all_allocate;[discriminate|].
repeat first [apply record_all_return|
lazymatch goal with |- record_prefix_all _ _ (Seq (Store (Op asm.Add [_;Const (n2w ?off)]) ?e) ?q) =>
apply(record_all_store (strlit "l") 24 e off q);[vm_compute;reflexivity|] end].
Qed.
Theorem fresh_list_keeps_cell {F} (s t : state 64 F) hp r a :
mapped s -> heap_ptr_at s hp -> w2n hp <= w2n heap_limit ->
w2n a + 8 <= w2n hp ->
evaluate (function_body guestFn_lst_new,s) = (r,t) ->
memory t a = memory s a.
Proof.
intros Map Heap Limit Below Run.
change (evaluate (DecCall (strlit "l") One (strlit "alloc")
[Const (n2w 24)] list_init_tail,s) = (r,t)) in Run.
destruct (heap_alloc_binding_cases _ _ _ _ s t r (proj1 Map) Run)
as [Keep|(size & ls & val & mid & last & Args & Param & Alloc & Tail & Memory & Keep)].
- exact (Keep a).
- change (Some [ValWord (n2w 24 : word 64)] = Some [ValWord size]) in Args.
injection Args as <-.
destruct (heap_alloc_return (set_locals ls (dec_clock s)) mid (n2w 24) val
(proj1 Map) Param Alloc) as (base & Base & Size & _ & -> & _ & _).
change (heap_ptr_at s base) in Base. unfold heap_ptr_at in Heap, Base.
rewrite Heap in Base. injection Base as <-.
specialize (Size Limit).
change (w2n (n2w 24 : word 64)) with 24 in Size.
assert (Fit : w2n hp + 24 <= dimword 64) by
(pose proof (w2n_lt (heap_next hp (n2w 24))); lia).
rewrite Memory.
set (entry := set_var (strlit "l") (ValWord hp) (set_locals (locals s) mid)) in *.
rewrite (checked_list_init_all entry last hp r
(mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Alloc Map)
(bind_same _ _ _) Fit Tail a Below).
exact (Keep a).
Qed.
End Qzfe4.

Module Qzfe5.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Example receipt_heap_track:output_tail_floor_check receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End Qzfe5.

Module Qzfe6.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63 Qz3c Qz2f9 Qz4b Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz635 Qzfe4 Qz963 Qz2ae Qz2a6 Qz64 Qz4d Qzdb Qz162.
Theorem heap_list_vector_storage {F}(s t:state 64 F) hp rv:
code s=guest_table -> heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
let data:=heap_next hp(n2w 24) in
exists esz cap,has_word s(strlit "esz")esz /\ has_word s(strlit "cap")cap /\
heap_ptr_at t(heap_next data(esz*cap)%w) /\ w2n data+w2n(esz*cap)%w<=w2n(heap_next data(esz*cap)%w)<=w2n heap_limit /\ rv=ValWord hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\
gas_cell t hp 0=panSem.Word data /\gas_cell t hp 8=panSem.Word(n2w 0) /\gas_cell t hp 16=panSem.Word cap.
Proof.
intros C Heap Limit Run;cbn zeta.
rewrite fresh_list_syntax in Run.
destruct(allocated_returning_binding _ _ _ _ _ _ _ C Run)
as(header & bytes & mid & last & Base & Room & High & Mem & Code & G & Arg & Tail & ->).
unfold heap_ptr_at in Heap;rewrite Heap in Base;injection Base as <-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as <-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(allocated_returning_binding _ _ _ _ one last rv Code Tail)
as(data & size & filled & done_ & Pointer & Space & Top & _ & _ & G2 & Sizes & Stores & ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as <-.
set(data:=heap_next hp(n2w 24))in *.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in *.
assert(Capacity:exists esz cap,has_word s(strlit "esz")esz /\has_word s(strlit "cap")cap /\size=(esz*cap)%w).
{ cbn [fresh_list_size extra.OPT_MMAP eval] in Sizes.
unfold one in Sizes;cbn [set_var set_locals locals] in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;
destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;
try discriminate Sizes;exists w,v;split;[exact E|split;[exact K|injection Sizes as <-;reflexivity]]. }
destruct Capacity as(esz & cap & Esz & Cap & ->).
assert(V:has_word two(strlit "l")hp /\has_word two(strlit "p")data /\has_word two(strlit "cap")cap).
{ unfold two,one,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L & P & K).
change(evaluate(log_stores,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(store_trace_sound two two done_ _ _ _ _ rv eq_refl (log_header_trace two hp data cap L P K) Stores)
as(-> & Globals & W).
exists esz,cap;split;[exact Esz|split;[exact Cap|split]].
- change(FLOOKUP(globals done_)(strlit "heap_ptr")=Some(ValWord(heap_next data(esz*cap)%w))).
rewrite Globals;change(FLOOKUP(globals filled)(strlit "heap_ptr")=Some(ValWord(heap_next data(esz*cap)%w))).
rewrite G2,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Space High)Top)|split;[reflexivity|split;[auto|]]].
change(gas_cell done_ hp 0=panSem.Word data /\gas_cell done_ hp 8=panSem.Word(n2w 0) /\gas_cell done_ hp 16=panSem.Word cap).
unfold gas_cell;repeat split;rewrite W,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor|
reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.

Theorem heap_list_vector_header {F}(s t:state 64 F) hp rv:
code s=guest_table -> heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
let data:=heap_next hp(n2w 24) in
exists cap,has_word s(strlit "cap")cap /\ rv=ValWord hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\
gas_cell t hp 0=panSem.Word data /\gas_cell t hp 8=panSem.Word(n2w 0) /\gas_cell t hp 16=panSem.Word cap.
Proof.
intros C Hp Limit Run.
destruct(heap_list_vector_storage s t hp rv C Hp Limit Run)as(esz & cap & _ & Cap & _ & _ & R & Size & Fields).
exists cap;exact(conj Cap(conj R(conj Size Fields))).
Qed.
End Qzfe6.

Module Qzfe7.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Definition stable_length_write : prog 64 :=
Store (increment (strlit "stable_logs") (n2w 8)) (Var Local (strlit "nl")).
Definition stable_write_mark (p:prog 64) :=
match p with Store (Op Add [Var Local k;Const off]) (Var Local n) =>
bool_decide (k=strlit "stable_logs") && bool_decide (n=strlit "nl") && bool_decide (off=n2w 8)
| _ => false end.
Definition stable_write_seq (p:prog 64) :=
match p with Seq a b => stable_write_mark a && negb(stable_write_mark b) | _ => false end.
Definition stable_alloc_site (p:prog 64) :=
match p with DecCall k _ f _ q => bool_decide (k=strlit "stable_logs") &&
bool_decide (f=strlit "lst_new") && stable_write_seq q | _ => false end.
Definition receipt_origins mark parent :=
origins_checked mark parent no_origin /\
excludes_site (disallowed_parent mark parent) (fun _=>true) receipt_prefix=true /\
mark receipt_prefix=false.
Example stable_store_origins :
receipt_origins stable_write_mark stable_write_seq /\ receipt_origins stable_write_seq stable_alloc_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma receipt_parent {F} mark parent (s u:state 64 F) q :
receipt_origins mark parent -> code s=guest_table ->
reached receipt_prefix s q u -> mark q=true ->
exists p v,reached receipt_prefix s p v /\ child_run p v q u /\ parent p=true.
Proof.
intros ((D & P) & Root & Off) C At Mark.
destruct(reached_incoming mark parent no_origin D P receipt_prefix s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.

Import Qzfe6.
Lemma stable_binding_layout {F} (s u:state 64 F) (out:word 64) :
mapped s -> pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_length_write u ->
exists hp data,has_word u(strlit "stable_logs")hp /\ w2n out+96<=w2n hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\ gas_cell u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct stable_store_origins as(First & Second).
destruct(receipt_parent _ _ _ _ _ First (proj1 M) At eq_refl)as(q & v & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [stable_write_seq] in Q;apply andb_true_iff in Q as(L & R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(receipt_parent _ _ _ _ _ Second (proj1 M) Seen ltac:(cbn [stable_write_seq];rewrite R;reflexivity))
as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [stable_alloc_site] in B.
apply andb_true_iff in B as(Names & _);apply andb_true_iff in Names as(K & N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ Prev)as C.
inversion Link;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as Bad;discriminate Bad end.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
pose proof H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as BodyEq; subst;
assert(Inside:reached receipt_prefix s (function_body guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H]) end.
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Inside eq_refl)
as(hp & Heap & Old & Limit).
destruct(heap_list_vector_header (set_locals ls(dec_clock x)) u hp val C Heap Limit ltac:(assumption))
as(cap & _ & -> & Room & Ptr & _).
exists hp,(heap_next hp(n2w 24));split;[apply bind_same|auto].
Qed.

Lemma stable_binding_pointer {F} (s u:state 64 F) (out:word 64) :
mapped s -> pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_length_write u ->
exists hp,has_word u(strlit "stable_logs")hp /\ w2n out+96<=w2n hp /\ w2n hp<=w2n heap_limit.
Proof.
intros M Floor At;destruct(stable_binding_layout s u out M Floor At)as(hp & data & Ptr & Old & Room & _).
exists hp;split;[exact Ptr|lia].
Qed.
End Qzfe7.

Module Qzfe8.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Definition stable_read_mark(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition stable_length_before_read(p:prog 64):=match p with
|Seq a b=>stable_write_mark a && stable_read_mark b|_=>false end.
Example stable_data_origins:receipt_origins stable_read_mark stable_length_before_read.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma stable_store_syntax p:stable_write_mark p=true -> p=stable_length_write.
Proof.
destruct p;try discriminate;unfold stable_write_mark;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as((K & N) & O).
apply bool_decide_spec in K,N,O;subst;reflexivity.
Qed.

Definition stable_ptr_read:=panLang.Load One(increment(strlit "stable_logs")(n2w 0)).
Theorem stable_buffer_read {F}(s u:state 64 F)(out:word 64) q v:
mapped s -> pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s (Dec(strlit "stable_lp")One stable_ptr_read q)u ->
eval u stable_ptr_read=Some v ->
exists data,v=ValWord data /\w2n out+96<=w2n data<=w2n heap_limit.
Proof.
intros M Floor At V.
destruct(receipt_parent _ _ _ _ _ stable_data_origins (proj1 M) At eq_refl)as(p & x & Seen & Edge & Q).
destruct p;try discriminate Q;cbn [stable_length_before_read] in Q;apply andb_true_iff in Q as(A & B).
apply stable_store_syntax in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached receipt_prefix s stable_length_write x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(stable_binding_layout s x out M Floor Site)as(hp & data & H & Old & Room & Ptr).
assert(Pos:has_word u(strlit "stable_logs")hp).
{ unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H. }
pose proof(increment_eval _ _ _ (n2w 8) H)as Addr.
assert(Cell:gas_cell u hp 0=panSem.Word data).
{ unfold gas_cell in *;rewrite(store_above x u _ (Var Local(strlit "nl")) _ (w2n hp+8)
(path_mapped _ _ _ _ M Site) Addr ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia) Write).
- exact Ptr.
- rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(list_field_value u _ _ _ _ _ Pos Cell V)|lia].
Qed.
End Qzfe8.

Module Qzfe9.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qzfe8 Qz7f Qz29f Qz1b Qz60 Qz387 Qz9a Qz12.
Definition log_index_address name:exp 64:=Op asm.Add[Var Local name;Panop Mul[Var Local(strlit "i");Const(n2w 8)]].
Definition stable_element_store := Store(log_index_address(strlit "stable_lp"))(panLang.Load One(log_index_address(strlit "lp"))).
Definition log_index_step :prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition stable_copy_body := Seq stable_element_store log_index_step.
Definition stable_copy_loop := While (Cmp Less (Var Local(strlit "i"))(Var Local(strlit "nl"))) stable_copy_body.
Definition stable_cursor {F}(s:state 64 F) data :=exists i,has_word s(strlit "stable_lp")data /\
has_word s(strlit "i")(n2w i) /\ w2n data+i*8<dimword 64.

Lemma log_index_value {F} (s:state 64 F) name data i:
has_word s name data ->has_word s(strlit "i")(n2w i) ->
eval s(log_index_address name)=Some(ValWord(data+n2w(i*8))%w).
Proof.
intros D I;unfold log_index_address;cbn [eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 8)+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.

Lemma stable_cursor_store {F}(s t:state 64 F)data:
stable_cursor s data ->evaluate(stable_element_store,s)=(None,t) ->stable_cursor t data.
Proof.
intros(i & D & I & Fit) W;exists i;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ W));auto.
Qed.

Lemma stable_copy_progress {F}(s t:state 64 F)data:
mapped s ->stable_cursor s data ->evaluate(stable_copy_body,s)=(None,t) ->stable_cursor t data.
Proof.
intros M (i & D & I & Fit) Run.
destruct(seq_done _ _ _ _ Run)as(u & Put & Step).
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(scalar_load_word _ _ _ V)as[w ->].
destruct(stored_word _ _ _ _ _ _ (log_index_value s _ data i D I) V Put)as(Domain & _).
rewrite(proj2 M)in Domain;apply ordinary_cell in Domain as(_ & Limit);rewrite frame_slot_offset in Limit by lia.
destruct(assignment_state _ _ _ _ Step)as(v & A & ->).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Iu:has_word u(strlit "i")(n2w i))by(unfold has_word;rewrite Loc;exact I).
rewrite(increment_eval _ _ _ _ Iu)in A;injection A as <-.
exists(i+1);split;[apply bind_other;[discriminate|unfold has_word;rewrite Loc;exact D]|].
rewrite <-word_add_n2w;split;[apply bind_same|].
change(heapEnd)with 33806089704 in Limit;change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition stable_copy_node(p:prog 64):=p=stable_copy_loop \/p=stable_copy_body \/p=stable_element_store \/p=log_index_step.
Theorem reachable_stable_cursor {F}(s u:state 64 F)data p:
mapped s ->stable_cursor s data ->reached stable_copy_loop s p u ->stable_cursor u data.
Proof.
intros M Init At.
assert(All:stable_copy_node p /\ stable_cursor u data).
{ induction At as[|q v p u Prev IH Edge];[split;[left;reflexivity|exact Init]|].
destruct IH as([->|[->|[->| ->]]] & Cursor).
- unfold stable_copy_loop in Edge;inversion Edge;subst.
+ split;[right;left;reflexivity|exact Cursor].
+ split;[left;reflexivity|].
match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
* eapply(stable_copy_progress (dec_clock v));[exact(path_mapped _ _ _ _ M Prev)|exact Cursor|eassumption].
* exfalso;match goal with H:evaluate(stable_copy_body,_)=(Some panSem.Continue,_) |- _ =>
exact(ordinary_or_raise_sound stable_copy_body eq_refl _ _ _ H) end.
- unfold stable_copy_body in Edge;inversion Edge;subst.
+ split;[right;right;left;reflexivity|exact Cursor].
+ split;[right;right;right;reflexivity|eapply stable_cursor_store;eassumption].
- inversion Edge.
- inversion Edge. }
exact(proj2 All).
Qed.
End Qzfe9.

Module Qzfea.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Definition receipt_counters := [(0,strlit "tx_regular_gas");(8,strlit "tx_state_gas_nat");
(48,strlit "tx_blob_gas_used");(16,strlit "tx_gas_used")].
Definition receipt_block_store(p:prog 64):=match p with
|Store(Op asm.Add [Var Global k;Const _])_=>bool_decide(k=strlit "bo") | _=>false end.
Example receipt_counter_sites_checked :
filter receipt_block_store (invariant_sites receipt_leaf receipt_prefix) =
map (fun entry=>accumulate(fst entry)(snd entry))receipt_counters.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_message_after_block_record {F}(start en ret:state 64 F) lower out :
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start message_wrapper en ->lower<=clock ret ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists bo,FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64.
Proof.
intros M B Prior Saved Visit Time Run.
pose proof(message_wrapper_consumes_clock _ _ _ Run)as Earlier.
destruct(block_record_before_message start en (lower+1) M B Prior Saved Visit ltac:(lia))as(bo & hp & Name & Heap & Old & Lim).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
destruct(message_buffer_allocated en ret _ C Run)as(buf & Ret & Ptr & Bound).
unfold ValWord in Ret;injection Ret as <-;rewrite Heap in Ptr;injection Ptr as <-.
exists bo;split.
- rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (message_wrapper,en) C eq_refl _ _ Run);exact Name.
- split;[exact Old|specialize(Bound Lim);change(w2n hp+96<=2952790016)in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.




Import Qzfe9.
Definition noncounter_receipt_sites {F}(s:state 64 F) frame :=
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) -> receipt_store p=true ->
p<>stable_length_write -> p<>stable_element_store -> receipt_block_store p=false ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) -> receipt_mutator f=true -> f<>strlit "lst_new" ->
calls_here p f args -> preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args).
End Qzfea.

Module Qzfeb.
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
Import Parameters.
Import Qz50 Qz7e Qz3 Qz5 Qz19d Qz659 Qz65a Qz70 Qz1 Qz17 Qz2ff Qz46 Qz3e Qz31f Qzfde Qz4b8 Qz630 Qz4b Qz63 Qz3c Qzef3 Qz2b7 Qz93f Qz2b8 Qzfdf Qz39b Qz1a3 Qz1a2 Qza8 Qz3a5 Qzfd7 Qzfea Qz1d Qz60f Qz34b Qz2f7.
Open Scope N_scope.
Local Opaque guest_table evaluate message_wrapper.
(* The calls of process_message_call: memzero(out,96) and the four message helpers. *)
Definition wrapper_call(f:funname)(args:list(exp 64)):bool:=
(bool_decide(f=strlit "memzero") &&match args with [Var Local k;Const n]=>bool_decide(k=strlit "out") &&(w2n n=?96)|_=>false end) ||
existsb(fun g=>bool_decide(f=strlit g))["account_deployable";"process_create_message";"process_message";"frame_state_gas_used"].
Example wrapper_body_checked:out_checked wrapper_call allocated_result_body=true /\
checked_writes(function_body guestFn_memzero)=true /\
checked_frame_control writes_global(frame_call(fun _=>false)0)(function_body guestFn_frame_state_gas_used)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition driver_call(f:funname):=List.In f(map strlit["account_deployable";"process_create_message";"process_message"]).


(* Endpoint preservation across a returning process_message_call for any word below its fresh
   output buffer. Only the three message helpers remain, as frames on their actual reached call
   entries inside this wrapper run. *)


(* The receipt array word bo+32 across the matched returning wrapper. *)
End Qzfeb.

Module Qzfec.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz50 Qz7e Qz3 Qz5 Qz19d Qz659 Qz65a Qz70 Qz1 Qz17 Qz2ff Qz46 Qz3e Qz31f.
Open Scope N_scope.
Import Qzfde.
(* Reachability along the body's own control flow, without entering callees. *)
Inductive top_reached {F}(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|top_root:top_reached root start root start
|top_seq_left p q s:top_reached root start(Seq p q)s ->top_reached root start p s
|top_seq_right p q s u:top_reached root start(Seq p q)s ->evaluate(p,s)=(None,u) ->top_reached root start q u
|top_branch g p q s w:top_reached root start(If g p q)s ->eval s g=Some(ValWord w) ->
top_reached root start(if negb(bool_decide(w=n2w 0))then p else q)s
|top_dec x sh e p s val:top_reached root start(Dec x sh e p)s ->eval s e=Some val ->sh=shape_of val ->
top_reached root start p(set_var x val s)
|top_cont key sh f args q s body ls rt val u:top_reached root start(DecCall key sh f args q)s ->
Qz7e.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh ->shape_of val=rt ->top_reached root start q(set_var key val(set_locals(locals s)u)).
Arguments top_root {F root start}.
Arguments top_seq_left {F root start}.
Arguments top_seq_right {F root start}.
Arguments top_branch {F root start}.
Arguments top_dec {F root start}.
Arguments top_cont {F root start}.
Lemma top_reached_reached {F}{root}{start:state 64 F}{p s}:top_reached root start p s ->reached root start p s.
Proof.
induction 1;[apply reached_root|..];(eapply reached_child;[exact IHtop_reached|]);
first[apply seq_left_run|apply seq_right_run;eassumption|apply branch_run;eassumption|apply dec_run;eassumption|eapply continuation_run;eassumption].
Qed.
Lemma top_trans {F} root(start:state 64 F)p s q u:top_reached root start p s ->top_reached p s q u ->top_reached root start q u.
Proof.
intros Head Tail;induction Tail;[exact Head|eapply top_seq_left;exact IHTail|eapply top_seq_right;[exact IHTail|eassumption]
|eapply top_branch;[exact IHTail|eassumption]|eapply top_dec;[exact IHTail|eassumption|eassumption]|eapply top_cont;[exact IHTail|eassumption..]].
Qed.
Section TopFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,top_reached root start p st ->calls_here p f args ->allow f args=true ->
has_word st(strlit "out")o ->Qz7e.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as <- <- end;split;[cbn [memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
Lemma top_checked_sound p:out_checked allow p=true ->forall s t r,top_reached root start p s ->evaluate(p,s)=(r,t) ->normal_control r ->
out_live a o w s ->memory t a=w /\(r=None ->has_word t out_name o).
Proof.
induction p;cbn [out_checked];intros Q st t r R E Good (Out & Live);try discriminate Q;pose proof E as E0;
pose proof(path_code _ _ (proj1 M) _ _ (top_reached_reached R))as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- triv.
- apply andb_true_iff in Q as[K B];apply name_apart in K.
destruct(eval st e)as[val|]eqn:V;[|triv];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|triv].
destruct(evaluate(p,_))as[o' u]eqn:Body;injection E as <- <-.
assert(In:out_live a o w (set_var m val st)).
{ split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Out]|exact Live]. }
destruct(IHp B _ _ _ (top_dec _ _ _ _ _ _ R V S) Body Good In)as(L & H).
split;[exact L|intros ->;specialize(H eq_refl);unfold has_word in *;cbn [set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct v;[|discriminate Q];apply name_apart in Q.
destruct(eval st e)as[val|];[|triv];destruct(is_valid_value _ _ _ _);[|triv];injection E as <- <-.
split;[exact Live|intros _;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- repeat match type of Q with context[match ?x with _=>_ end]=>destruct x;try discriminate Q end.
apply andb_true_iff in Q as[K Cb];apply bool_decide_spec in K;match type of K with ?k=_=>subst k end;apply N.leb_le in Cb.
destruct(eval st(Op asm.Add [Var Local out_name;Const w0]))as[[[dst]| |]|]eqn:A;try solve[triv].
destruct(eval st e0)as[val|];[|triv].
destruct(mem_stores _ _ _ _)as[mem|];injection E as <- <-;[|split;[exact Live|intros _;exact Out]].
pose proof A as A1;cbn [eval extra.OPT_MMAP] in A1;unfold has_word in Out;rewrite Out in A1;cbn in A1.
injection A1 as Dst;rewrite(proj1 WORD_ADD_0)in Dst.
assert(Low:w2n o<=w2n dst).
{ rewrite <-Dst,<-(n2w_w2n w0),frame_slot_offset by lia;lia. }
split;[|intros _;exact Out].
rewrite(store_above st _ _ e0 dst (w2n o) (path_mapped _ _ _ _ M (top_reached_reached R)) A Low E0 a ltac:(lia));exact Live.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st))as[o1 u]eqn:L.
destruct o1 as[x|].
+ injection E as <- <-;exact(IHp1 A _ _ _ (top_seq_left _ _ _ R) L Good (conj Out Live)).
+ destruct(IHp1 A _ _ _ (top_seq_left _ _ _ R) L Logic.I (conj Out Live))as[L1 H1].
exact(IHp2 B _ _ _ (top_seq_right _ _ _ _ R L) E Good (conj (H1 eq_refl) L1)).
- apply andb_true_iff in Q as [A B];destruct(eval st e)as[[[ww]| | ]|]eqn:G;try solve[triv].
pose proof(top_branch _ p1 p2 _ _ R G)as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good (conj Out Live))|exact(IHp2 B _ _ _ BR E Good (conj Out Live))].
- lazymatch type of R with top_reached _ _(Call ?x _ _)_=>destruct x as [[[[kind key]|] [handler|]]|] end;try destruct kind;try discriminate Q.
all:try(apply andb_true_iff in Q as[K Q];apply name_apart in K).
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|triv].
all:destruct(lookup_code _ _ _)as[[pc [ls sh]]|]eqn:L;[|triv].
all:destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:B.
all:destruct res as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof(Calls _ _ _ _ _ _ _ _ _ R (conj eq_refl eq_refl) Q Out Entry B Live)as D.
all:repeat match type of E with context[if ?b then _ else _]=>destruct b end;injection E as <- <-.
all:split;[exact D|intros Hn;try discriminate Hn;unfold has_word in *;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;try destruct(decide _);congruence].
- apply andb_true_iff in Q as [Q B];apply andb_true_iff in Q as [K Af];apply name_apart in K.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|triv].
destruct(lookup_code _ _ _)as[[pc [ls sh]]|]eqn:L;[|triv].
destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:Run.
destruct res as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof(Calls _ _ _ _ _ _ _ _ _ R (conj eq_refl eq_refl) Af Out Entry Run Live)as D.
destruct(_ && _)%bool eqn:Sh;[|triv];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[res z]eqn:Body;injection E as <- <-.
lazymatch type of Body with evaluate(_,?x)=_=>assert(In:out_live a o w x) end.
{ split;[unfold has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact D]. }
destruct(IHp B _ _ _ (top_cont _ _ _ _ _ _ _ _ _ _ _ R Entry Run S T) Body Good In)as(L1 & H1).
split;[exact L1|intros ->;specialize(H1 eq_refl);unfold has_word in *;cbn [set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct(eval st e);[destruct(_<=?_)|];triv.
Qed.
Theorem top_checked_frame p s t v:out_checked allow p=true ->top_reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->
has_word s out_name o ->memory s a=w ->memory t a=w.
Proof. intros Q R E Out Live;exact(proj1(top_checked_sound p Q s t _ R E Logic.I (conj Out Live))). Qed.
End TopFrame.
End Qzfec.

Module Qzfed.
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
Import Parameters.
Import Qz50 Qz7e Qz3 Qz5 Qz19d Qz659 Qz65a Qz70 Qz1 Qz17 Qz2ff Qz46 Qz3e Qz31f Qzfde Qz4b8 Qz630 Qz4b Qz63 Qz3c Qzef3 Qz2b7 Qz93f Qz2b8 Qzfdf Qz39b Qz1a3 Qz1a2 Qza8 Qz3a5 Qzfd7 Qzfea Qz1d Qz60f Qz34b Qz2f7.
Open Scope N_scope.
Local Opaque guest_table evaluate message_wrapper.
Import Qzfeb Qzfec.
(* wrapper_word_endpoint with the helper frames required only at top-level call nodes. *)
Lemma top_wrapper_calls_keep {F}(en x:state 64 F)(a o:word 64):
w2n a+8<=w2n o ->w2n o+96<=dimword 64 ->code x=guest_table ->top_reached message_wrapper en allocated_result_body x ->
(forall p st f args pc ls sh v u,driver_call f ->top_reached message_wrapper en p st ->calls_here p f args ->
Qz7e.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
forall p st f args pc ls sh v u,top_reached allocated_result_body x p st ->calls_here p f args ->wrapper_call f args=true ->
has_word st(strlit "out")o ->Qz7e.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=memory x a ->memory u a=memory x a.
Proof.
intros Below Fit Cx Body Driver p st f args pc ls sh v u R Here Allow Out Entry Run Live.
pose proof(path_code _ _ Cx _ _ (top_reached_reached R))as Cs.
unfold wrapper_call in Allow;apply orb_true_iff in Allow as[Zero|Helper].
- apply andb_true_iff in Zero as[Z Shape];apply bool_decide_spec in Z;subst f.
repeat match type of Shape with context[match ?x with _=>_ end]=>destruct x;try discriminate Shape end.
apply andb_true_iff in Shape as[K N];apply bool_decide_spec in K;apply N.eqb_eq in N;match type of K with ?k=_=>subst k end.
destruct Entry as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;unfold has_word in Out;rewrite Out in A;cbn in A;injection A as <-.
unfold lookup_code in L;rewrite Cs,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of N with w2n ?c=_=>rewrite <-(n2w_w2n c),N in Run end.
lazymatch type of Run with evaluate(_,?st0)=_=>set(entry:=st0)in Run end.
assert(D:has_word entry(strlit "dst")o)by reflexivity.
assert(Nw:has_word entry(strlit "n")(n2w 96))by reflexivity.
destruct(memzero_separate_range entry o 96 a D Nw ltac:(change(128<18446744073709551616);lia) ltac:(lia) (or_introl Below))as[W B].
assert(Ce:code entry=guest_table)by exact Cs.
assert(Layout:clocked_writes_separate(function_body guestFn_memzero)entry a 0).
{ split;[intros e value s0 dst val Rch _;exact(W e value s0 dst val Rch)|intros e value s0 dst Rch _;exact(B e value s0 dst Rch)]. }
rewrite(clocked_run_cell _ _ _ _ Ce Layout (function_body guestFn_memzero,entry)(reached_root _ _) (proj1(proj2 wrapper_body_checked)) _ _ Run (N.le_0_l _)).
exact Live.
- apply existsb_exists in Helper as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
1-3:lazymatch type of Here with calls_here _ ?f _=>
rewrite(Driver p st f args pc ls sh v u ltac:(cbn [driver_call map List.In];tauto) (top_trans _ _ _ _ _ _ Body R) Here Entry Run);exact Live end.
pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
exact(checked_returning_heap_frame(function_body guestFn_frame_state_gas_used)(set_locals ls(dec_clock st))
(word_points_to a(memory x a))(fun _=>false)0 _ Cs ltac:(intros f0 vs0 p0 ls0 rt0 Bad;discriminate Bad)
(proj2(proj2 wrapper_body_checked)) _ _ v (reached_root _ _) Run Live).
Qed.
(* Endpoint preservation across a returning process_message_call for any word below its fresh
   output buffer. Only the three message helpers remain, as frames on their actual reached call
   entries inside this wrapper run. *)
Theorem top_wrapper_word_endpoint {F}(en ret:state 64 F)(out a:word 64):
mapped en ->evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
w2n a+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st f args pc ls sh v u,driver_call f ->top_reached message_wrapper en p st ->calls_here p f args ->
Qz7e.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
memory ret a=memory en a.
Proof.
intros M Run Below Fit Driver.
pose proof(message_wrapper_consumes_clock _ _ _ Run)as Spent.
destruct(message_buffer_allocated en ret _ (proj1 M) Run)as(o & V & Hp & _);unfold ValWord in V;injection V as <-.
pose proof Run as Run0.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & Ret).
change(Some [ValWord(n2w 96:word 64)]=Some vs) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
pose proof Look as Look0.
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(heap_alloc_return entry mid (n2w 96) value (proj1 M) eq_refl Call) as (p & Heap & _ & _ & -> & Mem & _).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;rewrite Hp in Heap;injection Heap as <-.
set(x:=set_var(strlit "out")(ValWord out)(set_locals(locals en)mid))in Tail.
assert(Body:top_reached message_wrapper en allocated_result_body x).
{ assert(Root:top_reached message_wrapper en(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]allocated_result_body)en).
{ pose proof(@top_root F message_wrapper en)as R0;rewrite(proj1 wrapper_allocation)in R0 at 2.
refine(top_seq_right _ _ _ _ R0 _);rewrite evaluate_eqn;reflexivity. }
eapply top_cont;[exact Root|exists [ValWord(n2w 96)];split;[reflexivity|split;[exact Look0|lia]]|exact Call|reflexivity|reflexivity]. }
assert(Outx:has_word x(strlit "out")out)by(unfold has_word,x;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M (top_reached_reached Body)).
pose proof(top_wrapper_calls_keep en x a out Below Fit (proj1 Mx) Body Driver)as Calls.
pose proof(top_checked_frame allocated_result_body x a out (memory x a) Mx Below Fit wrapper_call Calls allocated_result_body x u _
(proj1 wrapper_body_checked) top_root Tail Outx eq_refl)as Kept.
subst ret;unfold leave_local;cbn [memory set_locals];rewrite Kept;unfold x;cbn [memory set_var set_locals];rewrite Mem;reflexivity.
Qed.
End Qzfed.

Module Qzfee.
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
Import Parameters.
Import Qz50 Qz7e Qz3 Qz5 Qz19d Qz659 Qz65a Qz70 Qz1 Qz17 Qz2ff Qz46 Qz3e Qz31f Qzfde Qz4b8 Qz630 Qz4b Qz63 Qz3c Qzef3 Qz2b7 Qz93f Qz2b8 Qzfdf Qz39b Qz1a3 Qz1a2 Qza8 Qz3a5 Qzfd7 Qzfea Qz1d Qz60f Qz34b Qz2f7.
Open Scope N_scope.
Local Opaque guest_table evaluate message_wrapper.
Import Qzfec Qzfeb Qzfde Qz93 Qz4d4 Qz162.
Import alignment.
Local Opaque allocated_result_body.
(* The wrapper's own control flow up to the account_deployable call. *)


Definition zero_call:=match allocated_result_body with Seq z _=>z|_=>Skip end.
Definition frame_scope:=match allocated_result_body with Seq _ d=>d|_=>Skip end.
Definition branch_seq:=match frame_scope with Dec _ _ _ b=>b|_=>Skip end.
Definition branch_if:=match branch_seq with Seq i _=>i|_=>Skip end.
Definition branch_rest:=match branch_seq with Seq _ r=>r|_=>Skip end.
Definition branch_guard:=match branch_if with If g _ _=>g|_=>Const(n2w 0) end.
Definition deploy_node:=match branch_if with If _ d _=>d|_=>Skip end.
Definition branch_else:=match branch_if with If _ _ e=>e|_=>Skip end.
Definition deploy_args:=match deploy_node with DecCall _ _ _ a _=>a|_=>[] end.
Definition deploy_tail:=match deploy_node with DecCall _ _ _ _ t=>t|_=>Skip end.
Definition zero_kind:=match zero_call with Call k _ _=>k|_=>None end.
Fixpoint dep_ahead(p:prog 64):bool:=match p with
|DecCall _ _ f _ b=>bool_decide(f=strlit "account_deployable")||dep_ahead b
|Call _ f _=>bool_decide(f=strlit "account_deployable")
|Seq a b|If _ a b=>dep_ahead a||dep_ahead b
|Dec _ _ _ b=>dep_ahead b
|_=>false end.
Local Transparent allocated_result_body.
Example wrapper_spine:
allocated_result_body=Seq zero_call frame_scope /\frame_scope=Dec(strlit "frame")One(Const(n2w 0))branch_seq /\
branch_seq=Seq branch_if branch_rest /\branch_if=If branch_guard deploy_node branch_else /\
deploy_node=DecCall(strlit "dep")One(strlit "account_deployable")deploy_args deploy_tail /\
zero_call=Call zero_kind(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)] /\zero_kind=Some(None,None) /\
dep_ahead zero_call=false /\dep_ahead branch_rest=false /\dep_ahead branch_else=false /\dep_ahead deploy_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque allocated_result_body zero_call frame_scope branch_seq branch_if branch_rest branch_guard deploy_node branch_else deploy_args deploy_tail zero_kind.


Definition prefix_state {F}(en s:state 64 F)(out:word 64):=
has_word s(strlit "out")out /\(exists hs,heap_ptr_at s hs /\aligned 3 hs /\w2n out<=w2n hs<=w2n heap_limit) /\
FLOOKUP(globals s)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals s)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs s=memaddrs en /\be s=be en /\(forall a,w2n a+8<=w2n out ->memory s a=memory en a).
Lemma alloc_prefix {F}(en u:state 64 F) out body ls rt val:code en=guest_table ->heap_ptr_at en out ->w2n out<=w2n heap_limit ->
Qz7e.entry_call en(strlit "alloc")[Const(n2w 96)]body ls rt ->
evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return val),u) ->
prefix_state en(set_var(strlit "out")val(set_locals(locals en)u))out.
Proof.
intros C Hp Lim(vs & A & L & Tick) Run.
change(Some [ValWord(n2w 96:word 64)]=Some vs) in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Be.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 96) val C eq_refl Run)as(p & Heap & Room & Hi & -> & Mem & G) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
unfold prefix_state,has_word,heap_ptr_at;cbn [set_var set_locals locals globals memory memaddrs be].
rewrite G;cbn [set_locals dec_clock set_clock globals] in *.
split;[rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]|].
split;[exists(heap_next out(n2w 96));rewrite FLOOKUP_UPDATE;destruct(decide _);[|congruence];split;[reflexivity|split;[apply aligned_align|]]|].
{ pose proof(Room ltac:(lia))as R;rewrite w2n_n2w,N.mod_small in R by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !FLOOKUP_UPDATE;destruct(decide _);[discriminate|];destruct(decide _);[discriminate|].
split;[reflexivity|split;[reflexivity|split;[exact Dom|split;[exact Be|intros a _;rewrite Mem;reflexivity]]]].
Qed.
Ltac spine_rw H:=destruct wrapper_spine as(S1 & S2 & S3 & S4 & S5 & S6 & _);
first[rewrite S1 in H|rewrite S2 in H|rewrite S3 in H|rewrite S4 in H|rewrite S5 in H|idtac].
End Qzfee.

Module Qzfef.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd.
Import Parameters.
Import alignment.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.
Lemma decl_exn {F} name sh e p(s t:state 64 F) x:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag x),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag x),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Example finish_tail_quiet:evm_free evm_quiet_fn(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_order_up cap cap' g:cap<=cap' ->scratch_order cap g ->scratch_order cap' g.
Proof. intros L(fp & sp & F1 & S1 & O);exists fp,sp;repeat split;try assumption;lia. Qed.
(* finish_child ending in EvmErr: raised before the pop the stack is unchanged; raised after
   the pop the parent is current and the scratch pointer is still below the popped record. *)
Import Qzeed Qzee9 Qz440 Qz444.


Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(decl_exn _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) base oev ocont rec ev x:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->
exists rec' ev',marked_placement t base oev ocont rec' ev' /\scratch_order(w2n rec')(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);pose proof(reached_global_shape root start p w _ _ P Gy)as Hg;destruct Hg as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,marked_placement u11 base oev ocont pr pa /\scratch_order(w2n pr)(globals u11)).
{ destruct Final as(pr & pa & Pl & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',marked_placement u11 base oev ocont rec' ev' /\scratch_order(w2n rec')(globals u11)).
{ pose proof(seq_cases _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' & Er & A1)|(y1 & A1 & E12)].
- injection Er as <-.
pose proof(marked_prog_placement fin_pre w w u11 fin_pre _ base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & _).
exists rec0,ev0;split;[exact P1|exact(cap_run fin_pre w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)].
- pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & Keep1).
pose proof(cap_run fin_pre w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(seq_cases _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' & Er & A2)|(y2 & A2 & E13)].
{ exfalso;injection Er as <-.
assert(Cy1:code y1=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_ev,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(seq_cases _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' & Er & A3)|(y3 & A3 & E14)].
{ exfalso;injection Er as <-.
assert(Cy2:code y2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_cont,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' & m48' & m56' & P3 & Gap' & _ & _ & _ & _ & _ & _).
pose proof(global_assign_effect _ _ _ _ A2)as Hy2;destruct Hy2 as(e2 & _ & Y2).
pose proof(global_assign_effect _ _ _ _ A3)as Hy3;destruct Hy3 as(e3 & _ & Y3).
assert(O3:scratch_order(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(frame_record_room ev0 Rd);lia|].
destruct O1 as(fp & sp & Fo1 & So1 & Oo);exists fp,sp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=guest_table)by exact(path_code _ _ C0 _ _ Ry3).
pose proof(seq_cases _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' & Er & A4)|(y4 & A4 & E15)].
+ injection Er as <-.
pose proof(marked_prog_placement fin_post y3 y3 u11 fin_post _ base oev ocont prev' parent Cy3(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4 & _).
exists prev',parent;split;[exact P4|exact(cap_run fin_post y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)].
+ exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(evm_free_sound(_,y4)(path_code _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' & ev' & Pf & Of).
exists rec',ev';split;[refine(placement_same_marked u11 _ _ _ _ _ _ _ _ Pf);reflexivity|exact Of].
Qed.
End Qzfef.

Module Qzff0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Import list.
Import finite_map alist.
Import Qz2b9 Qz196 Qz1 Qz7e.
Open Scope N_scope.
(* The start_child entry: eight scalar parameters, so every argument is a word and each
   parameter is bound to its argument. *)
Definition start_child_params:=List.map strlit ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Lemma start_child_table:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun k=>(k,One))start_child_params,(function_body guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rel_cons {A B}(R:A->B->Prop) x xs vs:LIST_REL R(x::xs)vs ->exists y ys,vs=y::ys /\R x y /\LIST_REL R xs ys.
Proof. inversion 1;subst;eauto. Qed.
Lemma rel_nil {A B}(R:A->B->Prop) vs:LIST_REL R [] vs ->vs=[].
Proof. inversion 1;reflexivity. Qed.
Theorem start_child_entry_words {F}(s:state 64 F)(vs:list(v 64)) pc ls rt:code s=guest_table ->
lookup_code(code s)(strlit "start_child")vs=Some(pc,(ls,rt)) ->
pc=function_body guestFn_start_child /\exists a b c d e f g h,vs=[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
ls=FEMPTY |++ ZIP(start_child_params,vs).
Proof.
intros C L;unfold lookup_code in L;rewrite C,start_child_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _;split;[reflexivity|].
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map start_child_params] in B.
do 8(let y:=fresh "y" in let S:=fresh "S" in let W:=fresh "W" in
let B2:=fresh "Bn" in destruct(rel_cons _ _ _ _ B)as(y & ? & -> & S & B2);clear B;rename B2 into B;cbn [snd] in S;destruct(shaped_one y(eq_sym S))as(W & ->)).
rewrite(rel_nil _ _ B).
do 8 eexists;split;reflexivity.
Qed.
Theorem start_child_entry {F}(s:state 64 F) args pc ls rt:code s=guest_table ->entry_call s(strlit "start_child")args pc ls rt ->
let e:=set_locals ls(dec_clock s) in
pc=function_body guestFn_start_child /\exists a b c d x f g h,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord b;ValWord c;ValWord d;ValWord x;ValWord f;ValWord g;ValWord h] /\
has_word e(strlit "cm")a /\has_word e(strlit "kind")b /\has_word e(strlit "child_mark")c /\has_word e(strlit "child_mem_mark")d /\
scalar_locals e resume_args.
Proof.
intros C(vs & A & L & _) e.
destruct(start_child_entry_words s vs pc ls rt C L)as(Pc & a & b & c & d & x & f & g & h & -> & ->).
split;[exact Pc|exists a,b,c,d,x,f,g,h;split;[exact A|]].
unfold e,has_word,scalar_locals;cbn [set_locals locals start_child_params List.map ZIP].
split;[|split;[|split;[|split]]];
[rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity..|].
intros k In;cbn [resume_args List.map List.In] in In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;
unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity.
Qed.
End Qzff0.

Module Qzff1.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4 Qz2f4.
Import list.
Import alist.
Import Qzef4 Qz2f4.
Open Scope N_scope.
(* The family {child_message}: the scratch message of a launch, handled inside the dispatch run. *)
Definition cm_w(f:funname):bool:=bool_decide(f=strlit "child_message").
Definition cm_reach:list funname:=map strlit
["op_dispatch"; "run_frames"; "process_message"; "process_create_message"; "child_message"; "generic_create";
"op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall";
"process_message_call"; "process_unchecked_system_transaction"; "process_checked_system_transaction";
"process_transaction"; "process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1";
"attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7";
"verify_stateless_new_payload"; "main"].

Definition cm_allowed(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))cm_reach).
Example cm_table:forallb(excluded_entry(w_call cm_w)cm_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Section Callee.
Context {F:Type}.
(* A call to a function that never reaches child_message, from a state reached outside
   child_message calls: the callee run is entirely outside child_message calls. *)


End Callee.


Ltac cmstep:=let g:=fresh in let a:=fresh in let H:=fresh in let E:=fresh in intros g a H;cbn [calls_here] in H;
first[(destruct H as[E _];subst;vm_compute;reflexivity)|destruct H].
End Qzff1.

Module Qzff2.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4.
Import list.
Import alist.
Import Qzef4 Qzff0.
Open Scope N_scope.
(* The memzero family. A memzero call whose [dst,dst+n) avoids an address leaves it unwritten. *)
Definition memzero_w(f:funname):bool:=bool_decide(f=strlit "memzero").




Lemma memzero_table:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition memzero_avoids {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma memzero_summary {F}(s:state 64 F) f args q ls rt a:code s=guest_table ->memzero_w f=true ->entry_call s f args q ls rt ->
memzero_avoids s args a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C Wf(vs & A & L & _)Ok;unfold memzero_w in Wf;apply bool_decide_spec in Wf;subst f.
unfold lookup_code in L;rewrite C,memzero_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map] in B.
destruct(rel_cons _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(rel_cons _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1);rewrite(rel_nil _ _ B1)in A.
cbn [snd] in S0,S1;destruct(shaped_one y0(eq_sym S0))as(d & ->);destruct(shaped_one y1(eq_sym S1))as(n & ->).
destruct(Ok d n A)as(Fit & Room & Sep).
apply(memzero_separate_range _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
End Qzff2.

Module Qzff3.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4.
Import list.
Import alist.
Import Qzef4 Qzff0 Qzff2 Qz2f4 Qz431 Qz4a.
Open Scope N_scope.
(* msg_new_scratch: m := scratch_alloc(176); memzero(m,176); return m. Its only stores are the
   memzero of the fresh [m,m+176), which lies in [fp,sp) of the call. *)
Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|_=>false end.
Definition alloc_only f:=bool_decide(f=strlit "scratch_alloc")||bool_decide(f=strlit "trap_with").
Example alloc_no_stores:forallb(excluded_entry is_store alloc_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition msg_scratch_body:prog 64:=DecCall(strlit "m")One(strlit "scratch_alloc")[panLang.Const(n2w 176)]
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "m");panLang.Const(n2w 176)])(panLang.Return(Var Local(strlit "m")))).
Lemma msg_scratch_table:FLOOKUP guest_table(strlit "msg_new_scratch")=Some([],(msg_scratch_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_alloc_table:FLOOKUP guest_table(strlit "scratch_alloc")=Some([(strlit "n",One)],(function_body guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem msg_scratch_writes {F}(e:state 64 F) fp sp a:code e=guest_table ->
FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->(w2n a+8<=w2n fp \/w2n sp<=w2n a) ->table_writes_separate msg_scratch_body e a.
Proof.
intros C Sp Fp Ord Out.
assert(Gen:forall q u,reached msg_scratch_body e q u ->is_store q=true ->table_writes_separate q u a ->True)by auto.
clear Gen.
assert(Main:forall q u,reached msg_scratch_body e q u ->is_store q=true ->
exists body en,reached body en q u /\table_writes_separate body en a).
{ intros q u R Sq.
destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q1 & u1 & E1 & R1)];[discriminate Sq|].
unfold msg_scratch_body in E1;inversion E1;subst.
- (* inside scratch_alloc: no stores *)
match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
assert(Al:alloc_only(strlit "scratch_alloc")=true)by(vm_compute;reflexivity).
pose proof(excluded_body is_store alloc_only alloc_no_stores _ _ _ _ _ _ C Ent Al)as X.
pose proof(excluded_reach is_store alloc_only alloc_no_stores q1(set_locals ls(dec_clock e))q u C X R1)as Off.
rewrite Sq in Off;discriminate Off.
- (* after scratch_alloc returned *)
match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs & A & L & _);cbn [extra.OPT_MMAP eval] in A;injection A as <-.
unfold lookup_code in L;rewrite C,scratch_alloc_table in L.
destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- _.
assert(Cn:code(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "n",One)],[ValWord(n2w 176)]))(dec_clock e))=guest_table)by exact C.
destruct(scratch_sized_return(n2w 176)_ _ _ Cn ltac:(unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)
as(p & low & Pp & Lp & Lq & Room & -> & _ & _).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as <-;rewrite Fp in Lp;injection Lp as <-.
specialize(Room Ord).
destruct(reach_first _ _ _ _ R1)as[(<- & <-)|(q2 & u2 & E2 & R2)];[discriminate Sq|].
inversion E2;subst.
+ destruct(reach_first _ _ _ _ R2)as[(<- & <-)|(q3 & u3 & E3 & R3)];[discriminate Sq|].
inversion E3;subst.
match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>rename En into Em end.
assert(Mw:memzero_w(strlit "memzero")=true)by(vm_compute;reflexivity).
eexists _,_;split;[exact R3|refine(memzero_summary _(strlit "memzero")_ _ _ _ a _ Mw Em _)].
* cbn [set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
* intros d n Ae;cbn [extra.OPT_MMAP eval] in Ae;unfold set_var in Ae;cbn [set_locals locals] in Ae;rewrite FLOOKUP_UPDATE in Ae.
destruct(decide _)as[_|Ne];[|contradiction].
injection Ae as <- <-.
change(w2n(n2w 176:word 64))with 176 in *;pose proof(w2n_lt sp).
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|lia]].
+ destruct(reach_first _ _ _ _ R2)as[(<- & <-)|(q3 & u3 & E3 & R3)];[discriminate Sq|inversion E3]. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Import Qz5f Qzeea Qz941.
Import Parameters.
Definition msg_scratch_w(f:funname):bool:=bool_decide(f=strlit "msg_new_scratch").
Definition msg_scratch_avoids {F}(s:state 64 F)(a:word 64):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
w2n fp<=w2n sp /\(w2n a+8<=w2n fp \/w2n sp<=w2n a).


(* At a call with ordered arenas and sp <= cur_cont, the fresh message misses a low word below
   scratchStart and every marked cell of the caller's frame. *)
End Qzff3.

Module Qzff4.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4.
Import list.
Import alist.
Import Qzef4 Qzff2 Qzff3 Qz431 Qz19f Qz3e Qz3c3 Qzee1 Qzdf2 Qz46.
Open Scope N_scope.
(* Stores relative to an unchanged local slot: every store is key+off with a scalar value
   (off+8<=N) or the value of a local listed in tab with a flat shape of n words
   (off+8*n<=N, off+8<=N). key is never assigned or rebound, tab locals are only rebound with
   their listed one-word shape; no calls. *)
Definition is_one_sh(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition flat_words(sh:shape):option N:=match sh with One=>Some 1
|Comb l=>if forallb is_one_sh l then Some(N.of_nat(length l)) else None|_=>None end.
Fixpoint tab_find(tab:list(varname*shape))(x:varname):option shape:=match tab with
|[]=>None|(y,sh)::r=>if bool_decide(y=x) then Some sh else tab_find r x end.
Definition value_ok(tab:list(varname*shape))(N off:N)(v:exp 64):bool:=
(scalar_exp v &&(off+8<=?N)) ||match v with Var Local x=>match tab_find tab x with
|Some sh=>match flat_words sh with Some n=>(off+8*n<=?N) &&(off+8<=?N)|None=>false end|None=>false end|_=>false end.
Fixpoint slot_only(key:varname)(tab:list(varname*shape))(N:N)(p:prog 64):bool:=match p with
| panLang.Store a v=>match fixed_offset key a with Some off=>value_ok tab N off v | None=>false end
| Seq a b|If _ a b=>slot_only key tab N a && slot_only key tab N b
| Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>is_one_sh sh' &&is_one_sh sh end && slot_only key tab N b
| Assign Local k _=>negb(bool_decide(key=k))
| panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma slot_framed key tab N p:slot_only key tab N p=true ->framed key p=true /\shape_checked p=true.
Proof.
induction p;cbn [slot_only framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
- apply Bool.andb_true_iff in H as(_ & B);exact(IHp B).
- destruct v;[|discriminate H];split;[exact H|reflexivity].
- apply Bool.andb_true_iff in H as(A & B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
- apply Bool.andb_true_iff in H as(A & B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
Qed.
Lemma one_val(v:panSem.v 64):shape_of v=One ->N.of_nat(length(flatten v))=1.
Proof. destruct v;cbn;intro H;try discriminate H;reflexivity. Qed.
Lemma flat_length(v:panSem.v 64) sh n:shape_of v=sh ->flat_words sh=Some n ->N.of_nat(length(flatten v))=n.
Proof.
intros <-;destruct v as[w|vs|nm fl];cbn [shape_of flat_words];intro H;[injection H as <-;reflexivity| |discriminate H].
destruct(forallb _ _)eqn:All;[injection H as <-|discriminate H].
rewrite map_length in *;clear -All;induction vs as[|x vs IH];[reflexivity|].
cbn [map forallb] in All;apply Bool.andb_true_iff in All as(X & R).
change(flatten(panSem.RStruct(x::vs)))with(flatten x++flatten(panSem.RStruct vs)).
rewrite app_length,Nat2N.inj_add,(one_val x)by(destruct(shape_of x);try discriminate X;reflexivity).
cbn [length];rewrite Nat2N.inj_succ,<-IH by exact R;lia.
Qed.
Lemma words_miss(a dst:word 64) ws:w2n dst+8*N.of_nat(length ws)<=dimword 64 ->
(w2n a+8<=w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact Logic.I|].
cbn [misses_words length] in *;rewrite Nat2N.inj_succ in Fit,Out;split.
- intro Eq;subst a;lia.
- destruct ws as[|w' ws'];[exact Logic.I|].
cbn [length] in Fit,Out,IH;rewrite Nat2N.inj_succ in Fit,Out.
assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia. }
apply IH;cbn [length];rewrite ?Nat2N.inj_succ;rewrite Step;lia.
Qed.
Definition tab_shaped {F}(tab:list(varname*shape))(s:state 64 F):=forall x sh v,tab_find tab x=Some sh ->FLOOKUP(locals s)x=Some v ->shape_of v=sh.
Theorem slot_only_writes {F} key tab N p:slot_only key tab N p=true ->forall(s:state 64 F) base a,has_word s key base ->tab_shaped tab s ->
w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->table_writes_separate p s a.
Proof.
intros Sl s base a K Ts Fit Out.
assert(Inv:forall q u,reached p s q u ->slot_only key tab N q=true /\has_word u key base /\tab_shaped tab u).
{ induction 1 as[|p' s' q u R IH Edge];[auto|].
destruct IH as(Sq & Ku & Tu);destruct Edge;cbn [slot_only] in Sq;try discriminate Sq.
- apply Bool.andb_true_iff in Sq as(Nk & Sb);apply Bool.andb_true_iff in Nk as(Nk & Tk);apply Bool.negb_true_iff in Nk.
split;[exact Sb|split].
+ unfold has_word,set_var;cbn [set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+ intros y sh' v' Ty Fy;unfold set_var in Fy;cbn [set_locals locals] in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as <-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;apply Bool.andb_true_iff in Tk as(A & B);destruct sh';try discriminate A;destruct sh;try discriminate B;congruence.
- apply Bool.andb_true_iff in Sq as(A & _);auto.
- apply Bool.andb_true_iff in Sq as(A & B);split;[exact B|].
destruct(slot_framed _ _ _ _ A)as(Fk & Sc).
split;[unfold has_word;rewrite(framed_sound key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(shape_checked_sound y _ Sc _ _ None H Logic.I)as Ss;unfold slot_shape in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A & B);destruct(negb _);auto. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as(Sq & Ku & Tu);cbn [slot_only] in Sq.
destruct(fixed_offset key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(fixed_address key e off u base Fo Ku)in D;injection D as <-.
unfold value_ok in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+ apply Bool.andb_true_iff in S as(Sv & Le);apply N.leb_le in Le.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(scalar_eval u v val Sv V)as(w & ->);apply words_miss;rewrite Fo';unfold ValWord;cbn [flatten length];change(N.of_nat 1)with 1;lia.
+ destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(flat_words sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1 & L2);apply N.leb_le in L1,L2.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
cbn [eval] in V;pose proof(flat_length val sh n(Tu m sh val Tm V)Fw)as Ln.
apply words_miss;rewrite Fo',Ln;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as(Sq & _);discriminate Sq.
Qed.
(* Parameter locals at a callee entry have their declared shapes. *)
Lemma zip_in_shape(ps:list(varname*shape))(vs:list(panSem.v 64)) x v:LIST_REL(fun p a=>snd p=shape_of a)ps vs ->
List.In(x,v)(ZIP(List.map fst ps,vs)) ->exists sh,List.In(x,sh)ps /\shape_of v=sh.
Proof.
induction 1 as[|p a ps vs Hp R IH];cbn [ZIP List.map List.In];[intros[]|].
intros[E|In];[injection E as <- <-;exists(snd p);destruct p;cbn in *;split;[left;reflexivity|congruence]|].
destruct(IH In)as(sh & I & S);exists sh;split;[right;exact I|exact S].
Qed.
Lemma entry_local_shape {F}(s:state 64 F) f(vs:list(panSem.v 64)) b(ls:fmap varname(panSem.v 64)) rt ps b0 rt0:code s=guest_table ->FLOOKUP guest_table f=Some(ps,(b0,rt0)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall x(v:panSem.v 64),FLOOKUP ls x=Some v ->exists sh,List.In(x,sh)ps /\shape_of v=sh.
Proof.
intros C T L x v Fx;unfold lookup_code in L;rewrite C,T in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as _ <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B.
rewrite FLOOKUP_FUPDATE_LIST in Fx;destruct(ALOOKUP _ x)as[w|]eqn:Al in Fx;[injection Fx as <-|discriminate Fx].
apply ALOOKUP_In in Al;apply in_rev in Al;exact(zip_in_shape _ _ _ _ B Al).
Qed.
(* child_message: pm := lds(ev+112); m := msg_new_scratch(); stores at m+k; return m. *)
Definition cm_entry:=match FLOOKUP guest_table(strlit "child_message")with Some e=>e|None=>([],(panLang.Skip,One))end.
Definition cm_params:=Eval vm_compute in fst cm_entry.
Definition cm_tab:=cm_params++[(strlit "stat",One)].
Definition cm_pm:exp 64:=match function_body guestFn_child_message with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition cm_rest:prog 64:=match function_body guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ r)=>r|_=>panLang.Skip end.
Example cm_shape:FLOOKUP guest_table(strlit "child_message")=Some(cm_params,(function_body guestFn_child_message,One)) /\
function_body guestFn_child_message=Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]cm_rest) /\
slot_only(strlit "m")cm_tab 176 cm_rest=true /\tab_find cm_tab(strlit "m")=None /\tab_find cm_tab(strlit "pm")=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma cm_tab_params x sh sh':tab_find cm_tab x=Some sh ->List.In(x,sh')cm_params ->sh'=sh.
Proof.
intros T I;unfold cm_params in I;cbn [List.In] in I.
repeat(destruct I as[E|I];[injection E as <- <-;vm_compute in T;injection T as <-;reflexivity|]);destruct I.
Qed.
Theorem child_message_summary {F}(s:state 64 F) args q ls rt a:code s=guest_table ->entry_call s(strlit "child_message")args q ls rt ->
msg_scratch_avoids s a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C Entry(fp & sp & Fp & Sp & Ord & Out).
destruct cm_shape as(T & Sh & Sl & Nm & Np).
pose proof Entry as(vs & _ & L & _).
pose proof(entry_local_shape s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Hq _ _;subst q.
set(e:=set_locals ls(dec_clock s)).
assert(Ce:code e=guest_table)by exact C.
change(table_writes_separate(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]cm_rest))e a).
assert(Main:forall q u,reached(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]cm_rest))e q u ->is_store q=true ->
exists body en,reached body en q u /\table_writes_separate body en a).
{ intros q u R Sq.
destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q1 & u1 & E1 & R1)];[discriminate Sq|].
inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(<- & <-)|(q2 & u2 & E2 & R2)];[discriminate Sq|].
inversion E2;subst.
- match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
pose proof Ent as(vs' & _ & L' & _);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=guest_table),msg_scratch_table in L'.
destruct(_ && _)%bool in L';[|discriminate L'];injection L' as <- _ _.
eexists _,_;split;[exact R2|].
apply(msg_scratch_writes _ fp sp a);[exact C|exact Sp|exact Fp|exact Ord|exact Out].
- match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs' & _ & L' & _);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=guest_table),msg_scratch_table in L'.
destruct(_ && _)%bool in L';[|discriminate L'];injection L' as <- <- _.
match type of Bv0 with evaluate(_,?st)=_=>destruct(allocated_message_globals st _ fp sp _ C Sp Fp Ord Bv0)as(m & -> & Lm & Hm & _) end.
eexists _,_;split;[exact R2|].
apply(slot_only_writes(strlit "m")cm_tab 176 cm_rest Sl _ m a).
+ unfold has_word,set_var;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+ intros x sh v Tx Fx;unfold set_var in Fx;cbn [set_locals locals] in Fx;rewrite !FLOOKUP_UPDATE in Fx.
destruct(decide _)as[<-|_];[rewrite Nm in Tx;discriminate Tx|].
destruct(decide _)as[<-|_];[rewrite Np in Tx;discriminate Tx|].
destruct(Shp x v Fx)as(sh' & I & S);rewrite S;exact(cm_tab_params x sh sh' Tx I).
+ pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in *;lia.
+ lia. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body & en & R' & Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
End Qzff4.

Module Qzff5.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import list.
Import alist.
Import Qz354 Qzff0 Qz93e Qzdf2 Qzef4 Qzff1 Qzff3 Qzff4.
Import Qzfce Qzeed Qzeee Qz441.
(* Option (b): a reach that is plain inside a callee body and family-avoiding from the root. *)
Lemma av_closed {F} W(r0:prog 64)(s0:state 64 F) root start ok:(forall f,ok f=true ->W f=false) ->
reach_closed(fun p w=>reached r0 s0 p w /\reached_av W root start p w)ok.
Proof.
intros Ok p s q u(R & A)E Dc Cc;split;[exact(reached_child _ _ _ _ _ _ R E)|].
destruct p;try(apply(av_step_nc W root start _ _ _ _ A E);intros f a H;cbn [calls_here] in H;destruct H;fail).
- eapply(av_step_call W);[exact A|exact E|split;reflexivity|apply Ok;eapply Cc;reflexivity].
- destruct(Dc _ _ _ _ _ eq_refl)as[->|Okf];[exact(av_step_cont W root start _ _ _ _ _ _ _ A E)|].
eapply(av_step_call W);[exact A|exact E|split;reflexivity|exact(Ok _ Okf)].
Qed.
(* callee_marked with the transport taken at a separate call node tr of the same call. *)
Theorem callee_marked_tr {F} W root(start:state 64 F) p tr st f args pc ls rt rec:code start=guest_table ->
(forall g,W g=true ->neutral g=true) ->forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true ->
residual_marked_av W root start ->marked_sum W root start ->
reached_av W root start p st ->W f=false ->neutral f=true ->calls_here p f args ->calls_here tr f args ->entry_call st f args pc ls rt ->
excludes_site sp_unsafe neutral tr=true ->check_live false tr=true ->directly_safe tr ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals st) ->
residual_marked pc(set_locals ls(dec_clock st)).
Proof.
intros C0 Wn Tab ResA Sum Ap Wf N Here Htr Entry Xs Lv Sf Cc O.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ Ap))as Cs.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
pose proof(av_step_call W root start _ _ _ _ _ _ Ap Edge Here Wf)as Ae.
apply(callee_family_marked W tr st f args pc ls rt rec Cs Wn Tab N Htr Entry Xs Lv Sf Cc O(residual_marked_av_at W root start _ _ ResA Ae)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' ev c Ev Cc' Fr B O' Mc.
exact(Sum p' s' g args' q ls' rt'(av_trans W root start _ _ p' s' Ae Ap')Wg Here' Entry' rec ev c Ev Cc' Fr B O' Mc).
Qed.
(* The family is a subset of these names; wstep discharges the non-entry side condition of a
   reached_av step at a concrete node: no call, a continuation/handler target, or a callee
   outside the names. *)
Definition w_names:list funname:=List.map strlit ["child_message";"memzero";"msg_new_scratch";"memcpy";"htab_new";"node_new_hashed";
"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy";"htab_new_scratch";"lst_new_scratch"].
Definition in_wn(g:funname):bool:=existsb(fun h=>bool_decide(h=g))w_names.
Ltac wstep Wl:=let g:=fresh "g" in let a:=fresh "a" in let Wg:=fresh "Wg" in let H:=fresh "H" in let Ne:=fresh "Ne" in
intros(g & a & ? & ? & Wg & H & _ & _ & Ne);cbn [calls_here] in H;
first[contradiction|exact(Ne eq_refl)|(destruct H as[?E _];subst;let Hl:=fresh in pose proof(Wl _ Wg)as Hl;vm_compute in Hl;discriminate Hl)].
(* The opcode dispatch class: op_dispatch, the call/create opcodes and generic_call/create.
   Their bodies only store (never the saved-mark cells), assign locals, raise, return, and call
   neutral functions, other dispatch functions, or start_child (only at the end of a launch suffix, see disp_ok). *)
Definition disp_names:list funname:=map strlit["op_dispatch";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";
"op_create";"op_create2";"generic_call";"generic_create"].
Definition disp_fn(f:funname):bool:=existsb(fun g=>bool_decide(g=f))disp_names.
Definition plain_call f args:prog 64:=panLang.Call(Some(None,None))f args.
Definition neutral_call_ok f args:bool:=excludes_site sp_unsafe neutral(plain_call f args) && check_live false(plain_call f args).
Definition dst_local(d:option(varkind*varname)):bool:=match d with None=>true | Some(Local,_)=>true | _=>false end.
(* The launch suffix of generic_call/generic_create, in phases:
   P1 after child_mark := scratch_mark(), P2 after child_mem_mark := frame_mem_mark(),
   P3 after cm := child_message(..), ending in start_child(cm,k,child_mark,child_mem_mark,..); return. *)
Inductive phase:=Off|P1|P2|P3.
Definition cmk:=strlit "child_mark".
Definition cmmk:=strlit "child_mem_mark".
Definition cmv:=strlit "cm".
Definition no_args(args:list(exp 64)):bool:=match args with []=>true|_=>false end.
Definition launch_args(args:list(exp 64)):bool:=match args with
|[Var Local a;panLang.Const k;Var Local x;Var Local y;_;_;_;_]=>bool_decide(a=cmv) &&negb(bool_decide(k=n2w 0)) &&bool_decide(x=cmk) &&bool_decide(y=cmmk)|_=>false end.
Fixpoint disp_ok(ph:phase)(p:prog 64):bool:=match ph with
| P1=>match p with DecCall k One f args q=>bool_decide(k=cmmk) &&bool_decide(f=strlit "frame_mem_mark") &&no_args args &&neutral_call_ok f args &&disp_ok P2 q|_=>false end
| P2=>match p with DecCall k One f args q=>bool_decide(k=cmv) &&bool_decide(f=strlit "child_message") &&neutral_call_ok f args &&disp_ok P3 q|_=>false end
| P3=>match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)=>bool_decide(f=strlit "start_child") &&launch_args args|_=>false end
| Off=>match p with
| panLang.Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
| panLang.Store _ _=>negb(mark_store p)
| Dec _ _ _ b=>disp_ok Off b
| Seq a b|If _ a b=>disp_ok Off a && disp_ok Off b
| panLang.Call(Some(d,h))f args=>dst_local d &&negb(bool_decide(f=strlit "start_child")) &&negb(cm_w f) &&(disp_fn f || neutral_call_ok f args) &&
match h with None=>true | Some(tag,(_,hb))=>bool_decide(tag=evm_tag) && disp_ok Off hb end
| DecCall k sh f args b=>if bool_decide(k=cmk) then (match sh with One=>true|_=>false end) &&bool_decide(f=strlit "scratch_mark") &&no_args args &&neutral_call_ok f args &&disp_ok P1 b
else (disp_fn f || neutral_call_ok f args) &&negb(cm_w f) && disp_ok Off b
| _=>false end end.
Example disp_table:forallb(fun d=>negb(disp_fn(fst d)) || disp_ok Off(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_keys:cmmk<>cmk /\cmv<>cmk /\cmv<>cmmk.
Proof. repeat split;intro H;inversion H. Qed.
Lemma child_message_callee {F}(s:state 64 F) args b ls rt:code s=guest_table ->entry_call s(strlit "child_message")args b ls rt ->
b=function_body guestFn_child_message.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
assert(T:exists ps,FLOOKUP guest_table(strlit "child_message")=Some(ps,(function_body guestFn_child_message,One)))by(eexists;vm_compute;reflexivity).
destruct T as(ps & T);rewrite T in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.




Lemma disp_callee {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->disp_fn f=true ->disp_ok Off b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof disp_table as All;rewrite forallb_forall in All.
pose proof(All _(Qz943.guest_table_in f _ T))as Ok;cbn [fst snd] in Ok;rewrite A in Ok;exact Ok.
Qed.


Lemma plain_direct f args:directly_safe(plain_call f args).
Proof. intros k In;reflexivity. Qed.
Section Disp.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Definition frame_inv(s:state 64 F):=exists rec ev,marked_placement s base oev ocont rec ev /\scratch_order(w2n rec)(globals s).
(* The launch facts at the tail start_child call, and what remains to be supplied there. *)
Definition launch_at(s:state 64 F)(rec c v m:word 64):=has_word s cmk c /\has_word s cmmk v /\has_word s cmv m /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n v<=w2n m /\w2n m+176<=w2n c /\w2n c<=w2n rec.
Definition start_site_ready(e:state 64 F)(m v:word 64):=mapped e /\empty_word e /\scratchStart<=w2n v.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Lemma frame_inv_same(s t:state 64 F):memory t=memory s ->globals t=globals s ->frame_inv s ->frame_inv t.
Proof.
intros M G(rec & ev & P & O);exists rec,ev;split;[exact(placement_same_marked s t _ _ _ _ _ M G P)|unfold scratch_order in *;rewrite G;exact O].
Qed.
Lemma GlR p w:reached root start p w ->good_locals size_good w.
Proof. intros P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P)). Qed.
Lemma EsR p w:reached root start p w ->empty_shaped w.
Proof. intros P;destruct Es as(y & Gy & Sy);destruct(reached_global_shape root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. Qed.
Lemma neutral_callee_inv p(s:state 64 F) f args pc ls rt o u:reached root start p s ->calls_here p f args ->
neutral_call_ok f args=true ->entry_call s f args pc ls rt ->frame_inv s ->
residual_marked pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv u.
Proof.
intros At Here Ok Entry(rec & ev & P & O)ResC Run Out.
pose proof(path_code _ _ C0 _ _ At)as Cs.
unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & Lc).
assert(N:neutral f=true)by(cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
destruct neutral_frame_globals as(Gev & Gcc).
pose proof(call_lift root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:frame_neutral pc=true).
{ unfold frame_neutral;rewrite(allowed_callee(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);
exact(allowed_callee(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs & _ & L & _).
pose proof(proj2(entry_good_locals size_good guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(excluded_body mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
destruct(marked_prog_placement pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR _ _ Rb)(EsR _ _ Rb)
(placement_same_marked s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResC Run)as(Pu & _).
exists rec,ev;split;[exact Pu|].
assert(Synth:exists r' u',evaluate(plain_call f args,s)=(r',u') /\heap_resumes r' /\globals u'=globals u).
{ destruct Entry as(vs' & A & L' & T);unfold plain_call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite A,L'.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,Run.
destruct Out as[(v & -> & Sh)|(v & ->)].
- rewrite Sh,(proj2(bool_decide_spec(rt=rt))eq_refl);cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]].
- cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]]. }
destruct Synth as(r' & u' & Run' & Hr & Gu).
pose proof(cap_run(plain_call f args)s u'(w2n rec)r' Cs Xc Lc(plain_direct f args)O Run' Hr)as Ou.
unfold scratch_order in *;rewrite <-Gu;exact Ou.
Qed.
Example neutral_cm:forallb(fun g=>cm_w g || cm_allowed g)neutral_names=true /\cm_allowed(strlit "start_child")=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma neutral_cm_allowed f:neutral f=true ->cm_w f=false ->cm_allowed f=true.
Proof.
intros N Wc;unfold neutral in N;apply existsb_exists in N as(g & In & E);apply bool_decide_spec in E;subst g.
pose proof(proj1 neutral_cm)as T;rewrite forallb_forall in T;pose proof(T f In)as H;rewrite Wc in H;exact H.
Qed.

(* child_message's run at a launch: its stores stay in [fp,sp) with sp<=cur_cont. *)
Lemma cm_residual(st:state 64 F) args q ls rt c fv rec:code st=guest_table ->entry_call st(strlit "child_message")args q ls rt ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->
w2n fv<=w2n c ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->w2n c<=w2n rec ->
residual_marked q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Cc Le.
assert(N:neutral(strlit "child_message")=true)by(vm_compute;reflexivity).
assert(Sum:forall a rec' ev',FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->w2n rec'+104<=w2n ev' ->marked_cells rec' ev' a ->
table_writes_separate q(set_locals ls(dec_clock st))a).
{ intros a rec' ev' Cc' B Ma;rewrite Cc in Cc';injection Cc' as <-.
apply(child_message_summary st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|right]]].
unfold marked_cells,stack_cells in Ma;lia. }
split.
- intros dst_e val_e u dst v rec' ev' R _ _ Ev Cc' Fr B D V a Ma.
destruct(neutral_reached_globals st _ args q ls rt _ u C N Entry R)as(_ & Gc);rewrite Gc in Cc'.
exact(proj1(Sum a rec' ev' Cc' B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev' R Ev Cc' Fr B D a Ma.
destruct(neutral_reached_globals st _ args q ls rt _ u C N Entry R)as(_ & Gc);rewrite Gc in Cc'.
exact(proj2(Sum a rec' ev' Cc' B Ma)_ _ _ _ R D).
Qed.
Definition continues {a}(r:option(result a)):=r=None \/(exists v,r=Some(panSem.Return v)) \/(exists v,r=Some(Exception evm_tag v)).
Ltac fis H:=refine(frame_inv_same _ _ _ _ H);reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v & D)|(v & D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Definition phase_ok(ph:phase)(s:state 64 F):Prop:=match ph with
| Off=>True
| P1=>exists rec c,has_word s cmk c /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\w2n c<=w2n rec
| P2=>exists rec c v,has_word s cmk c /\has_word s cmmk v /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n c<=w2n rec
| P3=>exists rec c v m,launch_at s rec c v m end.
Lemma upd_ne(l:fmap varname(v 64)) x y val:x<>y ->FLOOKUP(l |+ (x,val))y=FLOOKUP l y.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma upd_eq(l:fmap varname(v 64)) x val:FLOOKUP(l |+ (x,val))x=Some val.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma launch_args_shape args:launch_args args=true ->exists k a4 a5 a6 a7,k<>n2w 0 /\
args=[Var Local cmv;panLang.Const k;Var Local cmk;Var Local cmmk;a4;a5;a6;a7].
Proof.
intro T;destruct args as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7[|a8 r]]]]]]]]];
repeat(cbn [launch_args] in T;match type of T with context[match ?x with _=>_ end]=>is_var x;destruct x end);try discriminate T.
apply Bool.andb_true_iff in T as(T & Y);apply Bool.andb_true_iff in T as(T & X);apply Bool.andb_true_iff in T as(A & K).
apply bool_decide_spec in A,X,Y;apply Bool.negb_true_iff in K.
subst;exists w,a4,a5,a6,a7;split;[intro E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K|reflexivity].
Qed.
Lemma mmap_four {A B}(f:A->option B) x0 x1 x2 x3 xs y0 y1 y2 y3 ys:extra.OPT_MMAP f(x0::x1::x2::x3::xs)=Some(y0::y1::y2::y3::ys) ->
f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2 /\f x3=Some y3.
Proof. cbn [extra.OPT_MMAP];destruct(f x0),(f x1),(f x2),(f x3),(extra.OPT_MMAP f xs);intro H;try discriminate H;injection H as -> -> -> -> ->;auto. Qed.
(* The tail start_child call of a launch suffix keeps the frame invariant. *)
Lemma start_tail_inv(st:state 64 F) args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->
reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->
frame_inv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->frame_inv u.
Proof.
intros At Aa La I(rec0 & c & v & m & Lf) E Out.
pose proof(path_code _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as <- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(start_child_entry st args b ls rt Cs Entry)as(-> & a & k' & c' & d & x & f & g & h & A' & Cm & Kd & M48 & M56 & Sc).
destruct(launch_args_shape args La)as(k & a4 & a5 & a6 & a7 & Nz & ->).
destruct(mmap_four _ _ _ _ _ _ _ _ _ _ _ A')as(E0 & E1 & E2 & E3);cbn [eval] in E0,E1,E2,E3.
destruct Lf as(Hc & Hv & Hm & Cc0 & Sp & Fp & L1 & L1' & L2).
unfold has_word in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as <-;injection E1 as <-;injection E2 as <-;injection E3 as <-.
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & _);rewrite Cc0 in Cc;injection Cc as <-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))
as(Me & Ew & L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(call_lift root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(entry_good_locals size_good guest_sizes_good st _ vs _ ls rt Cs L)as(Gse & Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w /\reached_av W root start q w).
assert(ClS:reach_closed RrS fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(function_body guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(av_step_call W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
destruct(evaluate(function_body guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;noc2 Out|];injection E as <- <-.
destruct(marked_start_child_R RrS ClS(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child & recn & _ & Pn & On).
fis(ex_intro(fun r=>exists e,marked_placement v1 base oev ocont r e /\scratch_order(w2n r)(globals v1))recn(ex_intro _ child(conj Pn On))).
- injection E as <- <-;destruct Out as[D|[D|[(w & D)|(w & D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_R RrS ClS(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev Cs Qs Ds Gse Ese SubS R0S Me
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(Pn & On).
fis(ex_intro(fun r=>exists e,marked_placement v1 base oev ocont r e /\scratch_order(w2n r)(globals v1))rec0(ex_intro _ ev(conj Pn On))).
Qed.
Lemma no_enter_nc p(s:state 64 F) q u:(forall g a,~calls_here p g a) ->~enters_family W p s q u.
Proof. intros N(g & a & ls & rt & _ & H & _);exact(N g a H). Qed.
Lemma no_enter_at p(s:state 64 F) q u f l:calls_here p f l ->W f=false ->~enters_family W p s q u.
Proof.
intros Here Ncm(g & a & ls & rt & Wg & H & _);destruct p;cbn [calls_here] in Here,H;try contradiction;
destruct Here as[-> _];destruct H as[<- _];rewrite Ncm in Wg;discriminate Wg.
Qed.
Lemma no_enter_cont k sh f a tl(s:state 64 F) u:~enters_family W(DecCall k sh f a tl)s tl u.
Proof. intros(g & b & ls & rt & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Lemma no_enter_handler d tag key h f a(s:state 64 F) u:~enters_family W(panLang.Call(Some(d,Some(tag,(key,h))))f a)s h u.
Proof. intros(g & b & ls & rt & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Ltac dcall_pre E Cn A L Ck Entry:=
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as <- _;noc Cn];
destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as <- _;noc Cn];
destruct(clock _=?0)eqn:Ck;[injection E as <- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
Theorem disp_run(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->frame_inv(snd x) ->phase_ok ph(snd x) ->
forall r t,evaluate x=(r,t) ->continues r ->frame_inv t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(path_code _ _ C0 _ _ At)as Cs.
assert(Desc:forall ph' q u,child_run p st q u ->~enters_family W p st q u ->disp_ok ph' q=true ->frame_inv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->frame_inv v).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(child_decreases _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
(* summary of a dispatch or neutral callee run ending in Return or EvmErr *)
assert(Callee:forall f l pc ls rt o u,calls_here p f l ->entry_call st f l pc ls rt ->
(disp_fn f=true \/neutral_call_ok f l=true) ->cm_w f=false ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv u).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:frame_inv(set_locals ls(dec_clock st)))by fis I.
destruct Which as[Dp|Nc].
- pose proof(disp_callee st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(no_enter_at _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock st))).
{ destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f l)Cc O). }
exact(neutral_callee_inv p st f l pc ls rt o u At Here Nc Entry I ResC Run Out). }
destruct ph.
- (* outside launch suffixes *)
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn [disp_ok] in K;try discriminate K.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as _ <-;exact I.
+ (* Dec *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
pose proof(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply no_enter_nc;intros ? ? H;exact H)K ltac:(fis I)Logic.I _ _ B Cn)as Iu.
fis Iu.
+ (* Assign Local *) destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as <- <-;[|noc Cn].
fis I.
+ (* Store *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as <- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as <- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _ <-|injection E as <- _;noc Cn].
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top st base rec ev(marked_framed st base rec ev Chain))as(B & R).
exists rec,ev;split;[|exact O].
apply(marked_placement_keep st _ base oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn [memory set_memory];refine(misses_words_sound a _ _ _ _ _ _ Sm).
destruct(full_site ea eb)eqn:G.
* exact(marked_full_site_misses st ea eb rec ev dst val a(GlR _ _ At)(EsR _ _ At)G Ev R B D Vv(marked_cells_outside rec ev a B Cell)).
* apply Bool.negb_true_iff in K.
exact(proj1 ResA ea eb st dst val rec ev Aa G K Ev Cc R B D Vv a Cell).
+ (* Seq *) apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
* injection E as <- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L Cn).
* exact(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply no_enter_nc;intros ? ? H;exact H) K2(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L(or_introl eq_refl))Logic.I _ _ E Cn).
+ (* If *) apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K2 I Logic.I _ _ E Cn)].
+ (* Call *) destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K & Kh);apply Bool.andb_true_iff in K as(K & Which);apply Bool.andb_true_iff in K as(K & Ncm);apply Bool.andb_true_iff in K as(Dl & _);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
* destruct(negb _)eqn:Sh in E;[injection E as <- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Iu.
destruct d as[[[] xx]|];cbn [dst_local] in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[fis Iu|noc Cn].
-- injection E as <- <-;fis Iu.
* destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++ apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;noc Cn].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply no_enter_handler)Khb ltac:(fis Iu)Logic.I _ _ E Cn).
++ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & _);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+ (* DecCall *) dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
* (* child_mark := scratch_mark() opens a launch suffix *)
apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Sh1 & Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu & Sp).
destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct O as(fp & sp & Fg & Sg & _ & Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold has_word;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Ph1 _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
* apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(Which & Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Logic.I _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+ (* Raise *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as <- _;noc Cn);destruct(_ && _)%bool;injection E as _ <-;fis I.
+ (* Return *) rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as _ <-;fis I.
- (* P1: child_mem_mark := frame_mem_mark() *)
destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu & Fp).
destruct Ph as(rec & c & Hc & Cc & Sp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & _);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1 & _).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold has_word in *;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Ph2 _ _ Tail Cn)as Iz.
fis Iz.
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
- (* P2: cm := child_message(..) *)
destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(child_message_callee st l b ls rt Cs Entry)as Hb.
assert(ResCM:residual_marked b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
pose proof I as(rec'' & ev'' & P'' & fp'' & sp'' & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
exact(cm_residual st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le). }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(neutral_callee_inv _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
subst b.
destruct(child_message_globals(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m & -> & Lv & Lm & Gu).
destruct launch_keys as(K1 & K2 & K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold launch_at,has_word in *;cbn [set_var set_locals locals globals];rewrite Gu;cbn [set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|
split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(fis Iu)Ph3 _ _ Tail Cn)as Iz.
fis Iz.
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->.
refine(frame_inv_same u _ _ _(neutral_callee_inv _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
- (* P3: start_child(..); return *)
destruct p;cbn [disp_ok] in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;
destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs & La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply no_enter_nc;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+ injection E as <- <-;exact(start_tail_inv st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+ pose proof(start_tail_inv st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Iu.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval u1 e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as <- <-;[fis Iu|noc Cn].
Qed.
End Disp.
End Qzff5.

Module Qzff6.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz6d1 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff.
Import Parameters.
Import alignment.
(* The run_frames loop: Dec go 1 (Seq (While (go<>0) (Dec done 0 (Seq rf_disp rf_fin))) (Return 0)).
   rf_disp dispatches one opcode under try/catch; rf_fin runs frame_epilogue and either exits
   at the kind-0 base record (restoring the outer ev and cur_cont, go := 0) or pops via
   finish_child under try/catch. *)
Definition rf_loop:=match function_body guestFn_run_frames with Dec _ _ _(Seq(While _ b)_)=>b | _=>panLang.Skip end.
Definition rf_guard:exp 64:=panLang.Cmp NotEqual(Var Local(strlit "go"))(panLang.Const(n2w 0)).
Definition rf_disp:=match rf_loop with Dec _ _ _(Seq a _)=>a | _=>panLang.Skip end.
Definition rf_fin:=match rf_loop with Dec _ _ _(Seq _ b)=>b | _=>panLang.Skip end.
Definition rf_exit_guard:exp 64:=panLang.Cmp Equal(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 16)]))(panLang.Const(n2w 0)).
Definition rf_epilogue:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Definition rf_handler(v:string):prog 64:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit v)].
Definition rf_pop:prog 64:=Dec(strlit "err2")One(panLang.Const(n2w 0))
(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",rf_handler "err2"))))(strlit "finish_child")[]).
Definition rf_exit:prog 64:=Seq exit_ev(Seq exit_cont(Assign Local(strlit "go")(panLang.Const(n2w 0)))).
Example run_frames_shape:
function_body guestFn_run_frames=Dec(strlit "go")One(panLang.Const(n2w 1))(Seq(While rf_guard rf_loop)(panLang.Return(panLang.Const(n2w 0)))) /\
rf_loop=Dec(strlit "done")One(panLang.Const(n2w 0))(Seq rf_disp rf_fin) /\
rf_fin=If(panLang.Cmp NotEqual(Var Local(strlit "done"))(panLang.Const(n2w 0)))(Seq panLang.Skip(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop)))panLang.Skip.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rf_checks:disp_ok Off rf_disp=true /\neutral_call_ok(strlit "frame_epilogue")[]=true /\
neutral_call_ok(strlit "frame_exception")[Var Local(strlit "err2")]=true /\keeps_local(strlit "go")rf_disp=true /\
frame_neutral(rf_handler "err2")=true /\decls_good size_good(rf_handler "err2")=true /\excludes_site mark_store neutral(rf_handler "err2")=true /\
frame_neutral rf_epilogue=true /\decls_good size_good rf_epilogue=true /\excludes_site mark_store neutral rf_epilogue=true /\
excludes_site sp_unsafe neutral rf_epilogue=true /\check_live false rf_epilogue=true /\
excludes_site sp_unsafe neutral(rf_handler "err2")=true /\check_live false(rf_handler "err2")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint no_bc(p:prog 64):bool:=match p with
| panLang.Break|panLang.Continue=>false
| Dec _ _ _ b|DecCall _ _ _ _ b=>no_bc b
| Seq a b|If _ a b=>no_bc a && no_bc b
| panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_bc b
| _=>true end.
Theorem no_bc_sound {F}(x:prog 64*state 64 F):no_bc(fst x)=true ->
forall r t,evaluate x=(r,t) ->r<>Some panSem.Break /\r<>Some panSem.Continue.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E.
assert(Desc:forall q u,child_run p st q u ->no_bc q=true ->forall rr v,evaluate(q,u)=(rr,v) ->rr<>Some panSem.Break /\rr<>Some panSem.Continue).
{ intros q u Step Kq rr v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq rr v Ev). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [no_bc] in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- _;split;discriminate].
- destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;split;discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;split;discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;split;discriminate).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;split;discriminate).
destruct(negb _)eqn:Z;[|injection E as <- _;split;discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[[]|];try(injection E as <- _;split;discriminate);
try exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B ltac:(auto))K _ _ E).
all:exfalso;exact(proj1(Desc _ _(while_body_run _ _ _ _ G Nz C)ltac:(destruct p;reflexivity||exact K)_ _ B)eq_refl).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;split;discriminate).
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- _;split;discriminate.
+ destruct o as[[dst[[label[binding body]]|]]|];try(injection E as <- _;split;discriminate).
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- _;split;discriminate].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- _;split;discriminate].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;split;discriminate].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as <- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try(injection E as <- _;split;discriminate).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;split;discriminate];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail).
Qed.
Example rf_loop_no_bc:no_bc rf_loop=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque rf_loop rf_disp rf_fin.
Lemma cmp_eval {F}(s:state 64 F) c a b v:eval s(panLang.Cmp c a b)=Some v ->
exists x y,eval s a=Some(ValWord x) /\eval s b=Some(ValWord y) /\v=ValWord(if word_cmp c x y then n2w 1 else n2w 0).
Proof.
cbn [eval];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
intros E;injection E as <-;exists x,y;auto.
Qed.
Lemma framed_base_kind {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->gas_cell s base 16=panSem.Word(n2w 0).
Proof. intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[exact K|exact IH]. Qed.
Import Qzef4 Qzff1 Qzfce Qzeed Qz441 Qzfa4 Qzfef.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Definition go_key:=strlit "go".
Lemma frag_inv(p:prog 64)(s t:state 64 F) r:reached root start p s ->reached_av W root start p s ->excludes_site(w_call cm_w)cm_allowed p=true ->
frame_neutral p=true ->decls_good size_good p=true ->
excludes_site mark_store neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
frame_inv base oev ocont s ->evaluate(p,s)=(r,t) ->heap_resumes r ->frame_inv base oev ocont t.
Proof.
intros At Aa Xc Fn Dg Xm Xs Lv Ds(rec & ev & P & O)Run Hr.
pose proof(GlR root start C0 Dr Gs _ _ At)as Gl;pose proof(EsR root start Es _ _ At)as Em.
pose proof(path_code _ _ C0 _ _ At)as Cs.
pose proof(fragment_marked W root start C0 Wn Tab ResA MSum p s rec Aa Fn Xs Lv Ds(proj1(proj2 P))O)as ResP.
pose proof(marked_prog_placement p s s t p r base oev ocont rec ev Cs(reached_checked root start p s C0 Qr At)(reached_root _ _)Fn Dg Xm Gl Em P ResP Run)as Hp;destruct Hp as(Pt & _).
exists rec,ev;split;[exact Pt|exact(cap_run p s t(w2n rec)r(path_code _ _ C0 _ _ At)Xs Lv Ds O Run Hr)].
Qed.
Lemma call_direct f args d h:dst_local d=true ->(forall k,List.In k arena_fields ->match h with Some(_,(_,b))=>keeps_key k(fun _=>true)b | None=>true end=true) ->
directly_safe(panLang.Call(Some(d,h))f args).
Proof.
intros Dl Hb k In;cbn [keeps_key];destruct d as[[[] x]|];cbn in Dl;try discriminate Dl;cbn;
destruct h as[[e[x' b]]|];[rewrite(Hb k In);reflexivity|reflexivity|rewrite(Hb k In);reflexivity|reflexivity].
Qed.
Lemma exit_branch(y u:state 64 F) rec ev:marked_placement y base oev ocont rec ev ->gas_cell y rec 16=panSem.Word(n2w 0) ->
evaluate(rf_exit,y)=(None,u) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0)).
Proof.
intros P K E;unfold rf_exit in E.
pose proof(seq_cases _ _ _ _ _ E)as H;destruct H as[(r' & Er & _)|(z1 & A1 & E2)];[discriminate Er|].
pose proof(seq_cases _ _ _ _ _ E2)as H;destruct H as[(r' & Er & _)|(z2 & A2 & E3)];[discriminate Er|].
pose proof(stack_exit y z1 z2 base oev ocont rec ev(marked_stack y base oev ocont rec ev P)K A1 A2)as Hx;destruct Hx as(_ & Ev & Cc & _).
rewrite evaluate_eqn in E3;cbn [evaluate_body eval] in E3;destruct(is_valid_value _ _ _ _);[injection E3 as <-|discriminate E3].
cbn [set_kvar set_var set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
unfold go_key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
Lemma finish_child_lookup:FLOOKUP guest_table(strlit "finish_child")=Some([],(function_body guestFn_finish_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pop_branch(y u:state 64 F) rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->marked_placement y base oev ocont rec ev ->
scratch_order(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->frame_inv base oev ocont u.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_ & _ & _ & _ & Fh & Dh & Xh & _ & _ & _ & _ & _ & Sh0 & Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y |+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",rf_handler "err2"))))(strlit "finish_child")[])y0)
by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(path_code _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn [evaluate_body extra.OPT_MMAP] in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists [];auto).
assert(Eb:b=function_body guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,finish_child_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(call_lift root start y0 _ _ [] _ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(entry_good_locals size_good guest_sizes_good y0 _ [] _ ls rt Cy0 L)as(Gf & Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w /\reached_av W root start q w).
assert(ClF:reach_closed RrF fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(av_step_call W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
assert(Pe:marked_placement(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(placement_same_marked y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:scratch_order(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(function_body guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as <-.
pose proof(marked_finish_child_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev & parent & Pz & Oz & _).
exists prev,parent;split;[refine(placement_same_marked z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_ && _)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' & ev' & Pz & Oz).
assert(Rh:reached root start(rf_handler "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))
by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
assert(Ih:frame_inv base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(placement_same_marked z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(frag_inv _ _ _ None Rh Rha ltac:(vm_compute;reflexivity)Fh Dh Xh Sh0 Lh(call_direct _ _ None None eq_refl(fun _ _=>eq_refl))Ih B I)as Iz.
destruct Iz as(r1 & e1 & Pz1 & Oz1);exists r1,e1;split;[refine(placement_same_marked z _ _ _ _ _ _ _ _ Pz1);reflexivity|exact Oz1].
Qed.
Lemma rf_iter(s u:state 64 F):reached root start rf_loop s ->reached_av W root start rf_loop s ->frame_inv base oev ocont s ->evaluate(rf_loop,s)=(None,u) ->
(frame_inv base oev ocont u /\FLOOKUP(locals u)go_key=FLOOKUP(locals s)go_key) \/
(FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0))).
Proof.
intros R Ra I E;destruct run_frames_shape as(_ & Hl & Hf).
destruct rf_checks as(Kd & Ne & Nh & Kgo & Fh & Dh & Xh & Fe & De & Xe & Se & Le & Sh0 & Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq rf_disp rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s |+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq rf_disp rf_fin)s1)
by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:frame_inv base oev ocont s1)by(refine(frame_inv_same base oev ocont s _ _ _ I);reflexivity).
assert(Go1:FLOOKUP(locals s1)go_key=FLOOKUP(locals s)go_key)by exact(set_var_key s(strlit "done")(ValWord(n2w 0))go_key ltac:(unfold go_key;discriminate)).
pose proof(seq_cases _ _ _ _ _ B)as H;destruct H as[(r' & Er & _)|(y1 & A1 & B2)];[discriminate Er|].
assert(Rd:reached root start rf_disp s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(rf_disp,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(keeps_local_sound go_key(rf_disp,s1)Kgo None y1 A1(or_introl eq_refl))as Gy1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:(frame_inv base oev ocont u1 /\FLOOKUP(locals u1)go_key=FLOOKUP(locals y1)go_key) \/
(FLOOKUP(globals u1)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u1)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u1)go_key=Some(ValWord(n2w 0)))).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- (* done: epilogue, then exit or pop *)
pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step )as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(seq_cases _ _ _ _ _ B2)as H;destruct H as[(r' & Er & Sk)|(y1' & Sk & B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn [evaluate_body] in Sk;injection Sk as <-.
assert(Rb2:reached root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(seq_cases _ _ _ _ _ B3)as H;destruct H as[(r' & Er & _)|(y2 & A2 & B4)];[discriminate Er|].
assert(Re:reached root start rf_epilogue y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(frag_inv _ _ _ None Re Rea ltac:(vm_compute;reflexivity)Fe De Xe Se Le(call_direct _ _ None None eq_refl(fun _ _=>eq_refl))Iy1 A2 Logic.I)as Iy2.
pose proof(keeps_local_sound go_key(rf_epilogue,y1)eq_refl None y2 A2(or_introl eq_refl))as Gy2.
assert(Rx:reached root start(If rf_exit_guard rf_exit rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec & ev & P2 & O2).
pose proof P2 as(Ev2 & Cc2 & Ch2 & B0 & _).
rewrite evaluate_eqn in B4;cbn [evaluate_body] in B4.
destruct(eval y2 rf_exit_guard)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ rf_exit rf_pop _ _ G2)as Step2.
unfold rf_exit_guard in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k & z0 & Lk & Z0 & Wv).
cbn [eval] in Z0;injection Z0 as <-.
destruct(load_scalar_word _ _ _ _(global_increment_eval y2 _ _ (n2w 16) Cc2)Lk)as(k' & Ek & Kc);injection Ek as <-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+ right.
assert(K0:gas_cell y2 rec 16=panSem.Word(n2w 0)).
{ cbn [word_cmp] in Wv;destruct(bool_decide(k=n2w 0))eqn:Cmp.
- apply bool_decide_spec in Cmp;subst k;unfold gas_cell;rewrite Kc;reflexivity.
- subst w2.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Z2;discriminate Z2. }

exact(exit_branch y2 u1 rec ev P2 K0 B4).
+ left.
pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2 )as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(framed_base_kind y2 base base ev(marked_framed y2 base base ev Ch2))as K16.
unfold gas_cell in K16;rewrite Kc in K16;injection K16 as ->.
cbn [word_cmp] in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
split;[exact(pop_branch y2 u1 rec ev Rp Rpa P2 O2 NB B4)|].
rewrite(keeps_local_sound go_key(rf_pop,y2)ltac:(vm_compute;reflexivity)None u1 B4(or_introl eq_refl));exact Gy2.
- left;rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;injection B2 as <-;split;[exact Iy1|reflexivity]. }
destruct Fin as[(Iu & Gu)|(Ev & Cc & Gu)].
- left;split;[refine(frame_inv_same base oev ocont u1 _ _ _ Iu);reflexivity|].
cbn [set_locals locals];destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|]);rewrite Gu,Gy1;exact Go1.
- right;cbn [set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|exact Gu]).
Qed.
(* The loop: from a placed frame with go <> 0, a normally ending run_frames loop restores the
   outer ev and cur_cont saved in the base record. *)


End Loop.
End Qzff6.

Module Qzff7.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 LowCells.
Import Parameters.
Import alignment.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.


Import Qzeed Qzee9 Qz440 Qz444 Qzfa4.
Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(returned_decl_shape _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) base oev ocont rec ev ret:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->rec<>base ->scratch_order(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists prev parent,marked_placement t base oev ocont prev parent /\scratch_order(w2n prev)(globals t) /\w2n ev+280<=w2n prev /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);pose proof(reached_global_shape root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(record_load st rec0 48 v7 m48 ltac:(hw) V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(record_load st rec0 56 v8 m56 ltac:(hw) V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,marked_placement u11 base oev ocont prev parent /\scratch_order(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev /\low_kept low u11 s).
{ destruct Final as(pr & pa & Pl & Ord & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:has_word w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:has_word w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(fin_pre,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_pre,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(finish_pop_ev,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_ev,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(finish_pop_cont,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_cont,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(fin_post,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_post,a)Nq _ _ Bad x eq_refl)).
(* the pre-pop block *)
pose proof(seq_return_after fin_pre _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw
(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1 & Keep1).
pose proof(frag_low low LowH root start w y1 fin_pre None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:has_word y1(strlit "child_mark")m48)by(unfold has_word;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:has_word y1(strlit "child_mem_mark")m56)by(unfold has_word;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:gas_cell y1 rec0 48=panSem.Word m48)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:gas_cell y1 rec0 56=panSem.Word m56)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
(* the pop *)
pose proof(seq_return_after finish_pop_ev _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(seq_return_after finish_pop_cont _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
destruct(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)
as(prev' & m48' & m56' & P3 & Gap' & G48' & G56' & L1' & L2' & L3' & Mem3).
rewrite G48 in G48';injection G48' as <-;rewrite G56 in G56';injection G56' as <-.
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(global_assign_effect _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(global_assign_effect _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:scratch_order(w2n prev')(globals y3)).
{ destruct(cap_run fin_pre w y1(w2n rec0)None Cw SXp SLp fin_pre_direct ZOw A1 I)as(zfp & zsp & ZF1 & ZS1 & ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
(* the post-pop block *)
pose proof(seq_return_after fin_post _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_post y3 y3 y4 fin_post None base oev ocont prev' parent(path_code _ _ C0 _ _ Rpost)(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3
(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4 & _).
pose proof(frag_low low LowH root start y3 y4 fin_post None base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
assert(Hcm4:has_word y4(strlit "child_mark")m48).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Km' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:has_word y4(strlit "child_mem_mark")m56).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Kmm' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(path_code _ _ C0 _ _ Ry4)as Cy4.
(* scratch_release(child_mark): sp := m48 *)
pose proof E15 as E15'.
pose proof(call_then_return _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn [extra.OPT_MMAP eval] in Ar1;unfold has_word in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(release_result pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)y5)
by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(path_code _ _ C0 _ _ Ry5)as Cy5.
(* frame_mem_release(child_mem_mark): fp := m56 *)
pose proof E16 as E16'.
pose proof(call_then_return _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn [extra.OPT_MMAP eval] in Ar2;rewrite Y5 in Ar2;cbn [set_locals locals] in Ar2;unfold has_word in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(frame_release_result pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start fin_tail y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr fin_tail y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:scratch_order(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:marked_placement y6 base oev ocont prev' parent).
{ apply(marked_placement_keep y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn [set_locals memory];rewrite Mz2,Y5;cbn [set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
(* pc_add and the return *)
pose proof(marked_prog_placement fin_tail y6 y6 _ fin_tail _ base oev ocont prev' parent(path_code _ _ C0 _ _ Ry6)(reached_checked root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6
(ResF fin_tail y6 prev' RrY6 Ft SXt SLt fin_tail_direct(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend & _).
pose proof(frag_low low LowH root start y6 _ fin_tail _ base oev ocont prev' parent C0 Qr Ry6 Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6 ResL E17)as Lw6.
rewrite Tail in E17.
pose proof(call_then_return _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
pose proof(path_code _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn [extra.OPT_MMAP eval] in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(routine_keeps_global_sound _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn [evaluate_body eval] in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
exists prev',parent;split;[|split;[|split;[exact Gap'|]]].
- refine(placement_same_marked _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn [globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
- intros a La;etransitivity;[exact(Lw6 a La)|].
rewrite Y6;cbn [set_locals memory];rewrite Mz2,Y5;cbn [set_locals memory];rewrite Mz1,(Lw4 a La),Mem3,(Lw1 a La),Mw;reflexivity.
Qed.
End Qzff7.

Module Qzff8.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef LowCells.
Import Parameters.
Import alignment.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.
Import Qzeed Qzee9 Qz440 Qz444 Qzfa4.


Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(decl_exn _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) base oev ocont rec ev x:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->
exists rec' ev',marked_placement t base oev ocont rec' ev' /\scratch_order(w2n rec')(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);pose proof(reached_global_shape root start p w _ _ P Gy)as Hg;destruct Hg as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,marked_placement u11 base oev ocont pr pa /\scratch_order(w2n pr)(globals u11) /\low_kept low u11 s).
{ destruct Final as(pr & pa & Pl & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',marked_placement u11 base oev ocont rec' ev' /\scratch_order(w2n rec')(globals u11) /\low_kept low u11 w).
{ pose proof(seq_cases _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' & Er & A1)|(y1 & A1 & E12)].
- injection Er as <-.
pose proof(marked_prog_placement fin_pre w w u11 fin_pre _ base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & _).
pose proof(frag_low low LowH root start w u11 fin_pre _ base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw.
exists rec0,ev0;split;[exact P1|split;[exact(cap_run fin_pre w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)|exact Lw]].
- pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1 & Keep1).
pose proof(frag_low low LowH root start w y1 fin_pre None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
pose proof(cap_run fin_pre w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(seq_cases _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' & Er & A2)|(y2 & A2 & E13)].
{ exfalso;injection Er as <-.
assert(Cy1:code y1=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_ev,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(seq_cases _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' & Er & A3)|(y3 & A3 & E14)].
{ exfalso;injection Er as <-.
assert(Cy2:code y2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(evm_free_sound(finish_pop_cont,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' & m48' & m56' & P3 & Gap' & _ & _ & _ & _ & _ & _).
pose proof(global_assign_effect _ _ _ _ A2)as Hy2;destruct Hy2 as(e2 & _ & Y2).
pose proof(global_assign_effect _ _ _ _ A3)as Hy3;destruct Hy3 as(e3 & _ & Y3).
assert(O3:scratch_order(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(frame_record_room ev0 Rd);lia|].
destruct O1 as(fp & sp & Fo1 & So1 & Oo);exists fp,sp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=guest_table)by exact(path_code _ _ C0 _ _ Ry3).
pose proof(seq_cases _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' & Er & A4)|(y4 & A4 & E15)].
+ injection Er as <-.
pose proof(marked_prog_placement fin_post y3 y3 u11 fin_post _ base oev ocont prev' parent Cy3(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4 & _).
pose proof(frag_low low LowH root start y3 u11 fin_post _ base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
exists prev',parent;split;[exact P4|split;[exact(cap_run fin_post y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)|]].
intros a La;rewrite(Lw4 a La),Y3,Y2;exact(Lw1 a La).
+ exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(evm_free_sound(_,y4)(path_code _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' & ev' & Pf & Of & Lf).
exists rec',ev';split;[refine(placement_same_marked u11 _ _ _ _ _ _ _ _ Pf);reflexivity|split;[exact Of|]].
intros a La;exact(eq_trans(Lf a La)(f_equal(fun m=>m a)Mw)).
Qed.
End Qzff8.

Module Qzff9.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 LowCells Qzdc8 Qz5f Qz6d1 Qz843 Qzeba Qz72.
Import Parameters.
Import alignment.
Import Qz4b7.
Import Qzeed Qzeee Qzfa3.
Theorem marked_start_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) msg kind ret base oev ocont rec0 ev0 m48 m56:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
(forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp) ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->
mapped s ->has_word s(strlit "cm")msg ->has_word s(strlit "kind")kind ->kind<>n2w 0 ->empty_word s ->
scalar_locals s resume_args ->has_word s(strlit "child_mark")m48 ->has_word s(strlit "child_mem_mark")m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->
w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),w2n child+280<=w2n rec0 /\marked_placement t base oev ocont rec child /\scratch_order(w2n rec)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL Arena C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map) as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & Fa & Da & Xa & La).
destruct frame_start_fragment as(Fs & Ds & Xs & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);destruct(reached_global_shape root start p w _ _ P Gx)as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & endst & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set (s0:=st) in Body end.
destruct(seq_return_after child_prelude _ s0 endst ret
(fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body) as(u & Prefix & Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::resume_args) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn [resume_args List.map List.In] in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with |-context[FLOOKUP(locals u)?key]=>rewrite(framed_sound key child_prelude eq_refl _ _ _ Prefix Logic.I) end;
unfold s0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:has_word u(strlit "cm")msg /\has_word u(strlit "kind")kind).
{ split;unfold has_word;rewrite Keep_u by(cbn;auto);assumption. }
destruct(after_raise_guard _ _ _ _ _ _ _ Guard) as(G & Skip).
assert(Rs0:reached root start(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(function_body guestFn_start_child)s(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Skip.
destruct(call_then_return _ _ _ _ _ _ Skip) as(args & pc & ls & sh & value & opened & A & L & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call) as Normal.
assert(Ru:exists q,reached root start(Seq q after_open)u /\reached(function_body guestFn_start_child)s(Seq q after_open)u /\Rr(Seq q after_open)u /\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo & Ru & RuL & RuR & Nq).
assert(Rentry:reached root start after_open(set_locals(locals u)opened))
by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr after_open(set_locals(locals u)opened))
by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn [eval extra.OPT_MMAP] in A;rewrite(proj1 U),(proj2 U) in A;injection A as <-.
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st) in Call end.
(* prelude *)
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:scratch_order(w2n rec0)(globals s0))by(unfold s0;cbn [set_locals globals];exact Order).
assert(C1:code s0=guest_table)by(unfold s0;cbn [set_locals code];exact C).
destruct(marked_prog_placement child_prelude s0 s0 u child_prelude None base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0
(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))O0)Prefix)as(Pu & _).
pose proof(cap_run child_prelude s0 u(w2n rec0)None C1 Xp Lp prelude_direct O0 Prefix I)as Su.
pose proof(frag_low low LowH root start s0 u child_prelude None base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL Prefix)as Lpre.
(* frame_open *)
assert(Om0:scratch_order(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn [set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(cap_run child_prelude s0 u(w2n msg)None C1 Xp Lp prelude_direct Om0 Prefix I)as(fp & sp & Fpu & Spu & Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))
by exact(run_keeps_key(strlit "frame_mem_ptr")fp_allow fp_closed(child_prelude,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn [set_var set_locals globals] in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(gas_cell u msg 120)as[len]eqn:Len;destruct(gas_cell u msg 40)as[gas]eqn:Gas;destruct(gas_cell u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' & sp' & Fg & Sg & O');rewrite Fpu in Fg;injection Fg as <-;rewrite Spu in Sg;injection Sg as <-.
assert(K:has_word frame(strlit "kind")kind /\has_word frame(strlit "msg")msg) by(split;unfold has_word;change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) || change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU & _).
pose proof(returned_frame_open_length frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:empty_word frame).
{ destruct Ew as(w & Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(run_keeps_key(strlit "evm_empty")empty_allow empty_closed(child_prelude,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(marked_push frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(placement_same_marked u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)
Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)
as(child & rec & -> & Gap & Below & Record & Evt & Rt & N0 & N8 & N16 & Tail & B0 & B8).
destruct(Arena _ _ Ru)as(hp & fpa & spa & Ap & Oa).
assert(Ap':arena_pointers frame hp fpa spa)by exact Ap.
pose proof(opening_heap_frame frame opened ev0 kind msg hp fpa spa _(conj(proj1 Mu)(proj2 Mu))Ewu Ap' Oa
ltac:(destruct Ap as(_ & Fa9 & Sa9);rewrite Fpu in Fa9;injection Fa9 as <-;rewrite Spu in Sa9;injection Sa9 as <-;exact Place)Room
ltac:(unfold load_table;change(memory frame(msg+n2w 120)%w)with(gas_cell u msg 120);rewrite Len;exact Fit)
(proj1 Pu)(ex_intro _ rec0(proj1(proj2 Pu)))(proj1 K)(proj2 K)Call)as Hopen.
destruct Hopen as(_ & Lopen & _).
destruct(frame_open_record_order frame opened _ (proj1 Mu) Call)as(_ & (rec' & Rc & So)).
rewrite Rt in Rc;injection Rc as <-.
(* resume stores and frame_start *)
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=guest_table).
{ change(code opened=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:scalar_locals entry(strlit "csnap"::resume_args)).
{ intros k[<-|In].
- pose proof(shape_checked_sound (strlit "csnap") child_prelude eq_refl s0 u None Prefix Logic.I) as Shape.
unfold slot_shape,s0 in Shape;cbn [set_var set_locals locals] in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map (@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One) in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap")) as[[[w]|fs|ty fs]|] eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w & W);exists w;unfold has_word;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)
as(entry2 & final & out & At2r & Me2 & Ge2 & F48 & F56 & F0 & Upper & Body2 & End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,marked_cells rec0 ev0 a \/w2n rec0<=w2n a ->~Qzeed.resume_record_cells rec a).
{ intros a Where(off & Off & ->).
unfold marked_cells,stack_cells in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(framed_top opened base rec0 ev0(marked_framed opened base rec0 ev0 Tail))as(Bt & _).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(marked_keep opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(marked_framed opened base rec0 ev0 Tail)as Fc.
rewrite(base_offset opened base rec0 ev0 k Fc ltac:(lia));destruct(framed_base_above opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(framed_top opened base rec0 ev0 Fc);lia. }
assert(P2:marked_placement entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+ rewrite F0 by auto;exact N0.
+ rewrite F0 by auto;exact N8.
+ rewrite F0 by auto;exact N16.
+ exact Nz.
+ apply F48;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+ apply F56;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+ exact L1.
+ exact L2.
+ exact L3.
+ lia.
+ exact Tail2.
- split;unfold gas_cell;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF & LvF).
destruct(marked_prog_placement(function_body guestFn_frame_start)entry2 entry2 final(function_body guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(reached_checked root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2
(ResF _ entry2 rec At2r Fs XsF LvF frame_start_direct ltac:(rewrite Ge2;exact Rt) ltac:(rewrite Ge2;exact So))Body2)as(Pf & _).
pose proof(frag_low low LowH root start entry2 final(function_body guestFn_frame_start)_ base oev ocont rec child C0 Qr At2 Fs Ds Xs
(GlR _ _ At2)(EsR _ _ At2)P2 ResL Body2)as Lstart.
assert(RecLow:scratchStart<=w2n rec).
{ pose proof(open_preserves_arenas frame opened _(conj(proj1 Mu)(proj2 Mu))(ex_intro _ hp(ex_intro _ fpa(ex_intro _ spa(conj Ap' Oa))))Call I)as Ga.
destruct Ga as(h2 & f2 & s2 & (H2 & F2 & S2) & O2).
destruct So as(f3 & s3 & F3 & S3 & O3);rewrite F2 in F3;injection F3 as <-.
unfold ordered_arenas in O2;lia. }
pose proof(cap_run after_open entry endst(w2n rec)_ Ce Xa La after_open_direct So Rest I)as Send.
injection End2 as Mend Gend.
assert(Lall:low_kept low endst s).
{ intros a Lw;pose proof(LowH a Lw)as Ha.
rewrite Mend,(Lstart a Lw),Upper.
- change(memory opened a=memory s a);rewrite(Lopen a Ha);exact(Lpre a Lw).
- intros(off & Off & Ea);subst a;rewrite(cell_offset rec child off Record Below ltac:(lia))in Ha;lia. }
exists child,rec;split;[lia|split;[|split;[exact Send|exact Lall]]].
exact(placement_same_marked endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl
(placement_same_marked final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End Qzff9.

Module Qzffa.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd LowCells.
Import Parameters.
Import alignment.
Import Qzeed Qzee9 Qz440 Qz444.


Theorem marked_start_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok)(low:word 64->Prop) root(start s t:state 64 F) x base oev ocont rec0 ev0:
(forall a,low a ->w2n a<scratchStart) ->residual_low low root start ->
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->mapped s ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->
marked_placement t base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & _).
destruct frame_start_fragment as(_ & _ & _ & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);destruct(reached_global_shape root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s |+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=guest_table)by exact C.
assert(Inv:forall u r,evaluate(child_prelude,s0)=(r,u) ->heap_resumes r ->
marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u) /\low_kept low u s).
{ intros u1 r A Hr;split;[exact(proj1(marked_prog_placement child_prelude s0 s0 u1 child_prelude r base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))Order)A))|].
split;[exact(cap_run child_prelude s0 u1(w2n rec0)r C1 Xp Lp prelude_direct Order A Hr)|].
exact(frag_low low LowH root start s0 u1 child_prelude r base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL A). }
assert(Fin:marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u) /\low_kept low u s).
{ destruct(seq_cases _ _ _ _ _ B)as[(r' & Er & A)|(u1 & A & B2)].
- injection Er as <-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1 & O1 & Lw1).
destruct(seq_cases _ _ _ _ _ B2)as[(r' & _ & G)|(u2 & G & B3)].
+ destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
split;[exact(placement_same_marked u1 u _ _ _ _ _ Mg Gg P1)|split;[unfold scratch_order in *;rewrite Gg;exact O1|intros a La';rewrite Mg;exact(Lw1 a La')]].
+ exfalso;destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
assert(Cu2:code u2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(seq_cases _ _ _ _ _ B3)as[(r' & _ & Sk)|(u3 & Sk & B4)].
* rewrite evaluate_eqn in Sk;discriminate Sk.
* rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(seq_cases _ _ _ _ _ B4)as[(r' & Eq & Op)|(u4 & Op & Af)].
-- injection Eq as <-.
exact(evm_free_sound(sc_open,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(after_open_quiet u4 u x Cu4 Af). }
destruct Fin as(Pu & Ou & Lu);split;[refine(placement_same_marked u _ _ _ _ _ _ _ _ Pu);reflexivity|split;[exact Ou|exact Lu]].
Qed.
End Qzffa.

Module Qzffb.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f Qzff5 LowCells Qzff9 Qzffa Qz5f Qz2b7 Qzff0 Qz354 Qzdf2 Qz93e Qzef4 Qzff1 Qzff3 Qzff4.
Import list.
Import alist.
Import Parameters.
Import alignment.
(* The dispatch class keeps the low cells: every continuing run from frame_inv leaves them
   unchanged. Intermediate frame invariants come from disp_run. *)
Import Qzfce Qzeed Qz441 Qzef4 Qzff1 Qz2f4.
Section DispLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Definition dinv:=frame_inv(F:=F)base oev ocont.
Lemma neutral_callee_low p(s:state 64 F) f args pc ls rt o u:reached root start p s ->calls_here p f args ->
neutral_call_ok f args=true ->entry_call s f args pc ls rt ->dinv s ->
residual_low low pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->low_kept low u s.
Proof.
intros At Here Ok Entry(rec & ev & P & O)ResLC Run.
pose proof(path_code _ _ C0 _ _ At)as Cs.
unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & Lc).
assert(N:neutral f=true)by(cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
destruct neutral_frame_globals as(Gev & Gcc).
pose proof(call_lift root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:frame_neutral pc=true).
{ unfold frame_neutral;rewrite(allowed_callee(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);
exact(allowed_callee(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs & _ & L & _).
pose proof(proj2(entry_good_locals size_good guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(excluded_body mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
exact(frag_low low LowH pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR root start C0 Dr Gs _ _ Rb)(EsR root start Es _ _ Rb)
(placement_same_marked s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResLC Run).
Qed.
Lemma fragment_low_fam p(s:state 64 F):reached_av W root start p s ->code s=guest_table ->
excludes_site(w_call cm_w)cm_allowed p=true ->residual_low low p s.
Proof.
intros Ap C Xb.
apply(family_residual_low W low p s(residual_low_av_at W low root start _ _ ResLA Ap)).
intros body e'(p' & s' & g & args' & ls' & rt' & Ap' & Wg & Here' & Entry' & ->) a La.
assert(Ncm:cm_w g=false).
{ pose proof(excluded_reach _ _ cm_table _ _ p' s' C Xb(av_reached _ _ _ _ _ Ap'))as Off.
destruct p';cbn [calls_here] in Here';try contradiction;destruct Here' as[-> _];cbn [w_call] in Off;exact Off. }
exact(LSum p' s' g args' body ls' rt'(av_trans W root start _ _ p' s' Ap Ap')Wg Ncm Here' Entry' a La).
Qed.
Lemma callee_low_fam p(s:state 64 F) f args pc ls rt:reached_av W root start p s ->code s=guest_table ->calls_here p f args ->
entry_call s f args pc ls rt ->cm_allowed f=true ->W f=false ->residual_low low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry Al Wf.
assert(Edge:child_run p s pc(set_locals ls(dec_clock s))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(fragment_low_fam _ _(av_step_call W root start _ _ _ _ _ _ Aa Edge Here Wf)C(excluded_body _ _ cm_table _ _ _ _ _ _ C Entry Al)).
Qed.
Lemma w_call_low p(s:state 64 F) f args pc ls rt:reached_av W root start p s ->W f=true ->cm_w f=false ->calls_here p f args ->
entry_call s f args pc ls rt ->residual_low low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa Wf Ncm Here Entry.
assert(S:forall a,low a ->table_writes_separate pc(set_locals ls(dec_clock s))a)by(intros a La;exact(LSum p s f args pc ls rt Aa Wf Ncm Here Entry a La)).
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(S a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(S a La)_ _ _ _ R D).
Qed.
Lemma callee_low_any p(s:state 64 F) f args pc ls rt:reached_av W root start p s ->code s=guest_table ->calls_here p f args ->
entry_call s f args pc ls rt ->neutral f=true ->cm_w f=false ->residual_low low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry N Ncm;destruct(W f)eqn:Wf;[exact(w_call_low p s f args pc ls rt Aa Wf Ncm Here Entry)|].
exact(callee_low_fam p s f args pc ls rt Aa C Here Entry(neutral_cm_allowed f N Ncm)Wf).
Qed.

Lemma cm_residual_low(st:state 64 F) args q ls rt c fv:code st=guest_table ->entry_call st(strlit "child_message")args q ls rt ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->
w2n fv<=w2n c ->scratchStart<=w2n fv ->residual_low low q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Lo.
assert(Sum:forall a,low a ->table_writes_separate q(set_locals ls(dec_clock st))a).
{ intros a La;apply(child_message_summary st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|left]]].
pose proof(LowH8 a La);lia. }
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(Sum a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(Sum a La)_ _ _ _ R D).
Qed.
Lemma callee_frame_inv p(st:state 64 F) f l pc ls rt o u:reached root start p st ->reached_av W root start p st ->calls_here p f l ->entry_call st f l pc ls rt ->
(disp_fn f=true \/neutral_call_ok f l=true) ->cm_w f=false ->dinv st ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->dinv u.
Proof.
intros At Aa Here Entry Which Ncm I Run Out;pose proof(path_code _ _ C0 _ _ At)as Cs.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(disp_callee st f l pc ls rt Cs Entry Dp)as Kb.
pose proof(call_lift root start st p f l pc ls rt At Here Entry)as Lift.
assert(Aav:reached_av W root start pc(set_locals ls(dec_clock st))).
{ apply(av_child _ _ _ _ _ _ _ Aa);[destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]|exact(no_enter_at W _ _ _ _ _ _ Here(Wd f Dp))]. }
refine(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(pc,_)Off(Lift _ _(reached_root _ _))Aav Kb Ie Logic.I o u Run _).
destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock st))).
{ destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f l)Cc O). }
exact(neutral_callee_inv root start base oev ocont C0 Dr Gs Es p st f l pc ls rt o u At Here Nc Entry I ResC Run Out).
Qed.
Lemma low_trans(s u t:state 64 F):low_kept low t u ->low_kept low u s ->low_kept low t s.
Proof. intros A B a La;rewrite(A a La);exact(B a La). Qed.
Ltac lsame:=intros ? ?;reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v & D)|(v & D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Ltac dcall_pre E Cn A L Ck Entry:=
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as <- _;noc Cn];
destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as <- _;noc Cn];
destruct(clock _=?0)eqn:Ck;[injection E as <- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
(* The tail start_child call of a launch suffix keeps the low cells. *)
Lemma start_tail_low(st:state 64 F) args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->
reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->
dinv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->low_kept low u st.
Proof.
intros At Aa La I(rec0 & c & v & m & Lf) E Out.
pose proof(path_code _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as <- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(start_child_entry st args b ls rt Cs Entry)as(-> & a & k' & c' & d & x & f & g & h & A' & Cm & Kd & M48 & M56 & Sc).
destruct(launch_args_shape args La)as(k & a4 & a5 & a6 & a7 & Nz & ->).
destruct(mmap_four _ _ _ _ _ _ _ _ _ _ _ A')as(E0 & E1 & E2 & E3);cbn [eval] in E0,E1,E2,E3.
destruct Lf as(Hc & Hv & Hm & Cc0 & Sp & Fp & L1 & L1' & L2).
unfold has_word in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as <-;injection E1 as <-;injection E2 as <-;injection E3 as <-.
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & _);rewrite Cc0 in Cc;injection Cc as <-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))
as(Me & Ew & L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(call_lift root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(entry_good_locals size_good guest_sizes_good st _ vs _ ls rt Cs L)as(Gse & Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR root start Es _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w /\reached_av W root start q w).
assert(ClS:reach_closed RrS fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(function_body guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(av_step_call W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(callee_low_fam _ st _ _ _ ls rt Aa Cs(conj eq_refl eq_refl)Entry(proj2 neutral_cm)Wsc)as ResLC.
assert(ArenaC:forall q w,reached(function_body guestFn_start_child)(set_locals ls(dec_clock st))(Seq q after_open)w ->
exists hp fp sp,arena_pointers w hp fp sp /\ordered_arenas hp fp sp)by(intros q w Rw;exact(Arena q w(reached_trans _ _ _ _ _ _ Rb Rw))).
destruct(evaluate(function_body guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;noc2 Out|];injection E as <- <-.
destruct(marked_start_child_low_R RrS ClS low(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v LowH ResLC ArenaC Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child & recn & _ & _ & _ & Lw).
exact Lw.
- injection E as <- <-;destruct Out as[D|[D|[(w & D)|(w & D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_low_R RrS ClS low(function_body guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev LowH ResLC Cs Qs Ds Gse Ese SubS R0S Me
(placement_same_marked st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(_ & _ & Lw).
exact Lw.
Qed.
Theorem disp_low(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->dinv(snd x) ->phase_ok ph(snd x) ->
forall r t,evaluate x=(r,t) ->continues r ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(path_code _ _ C0 _ _ At)as Cs.
assert(DR:forall ph' q u,reached root start q u ->reached_av W root start q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->dinv v)
by(intros ph' q u Rq Raq Kq Iu Pu rr v Ev Cv;exact(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(q,u)ph' Rq Raq Kq Iu Pu rr v Ev Cv)).
assert(Desc:forall ph' q u,child_run p st q u ->~enters_family W p st q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->low_kept low v u).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(child_decreases _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
assert(Callee:forall f l pc ls rt o u,calls_here p f l ->entry_call st f l pc ls rt ->
(disp_fn f=true \/neutral_call_ok f l=true) ->cm_w f=false ->
evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->low_kept low u st).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(disp_callee st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(no_enter_at W _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v & -> & _)|(v & ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold neutral_call_ok in Nc;apply Bool.andb_true_iff in Nc as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
exact(neutral_callee_low p st f l pc ls rt o u At Here Nc Entry I(callee_low_any p st f l pc ls rt Aa Cs Here Entry N Ncm)Run). }
destruct ph.
- destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn [disp_ok] in K;try discriminate K.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E;injection E as _ <-;lsame.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
exact(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply no_enter_nc;intros ? ? H;exact H) K ltac:(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity)Logic.I _ _ B Cn).
+ destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as <- <-;[lsame|noc Cn].
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as <- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as <- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _ <-|injection E as <- _;noc Cn].
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top st base rec ev(marked_framed st base rec ev Chain))as(B & R).
destruct(frame_record_room ev R)as(_ & Lo).
intros a La;cbn [memory set_memory];refine(misses_words_sound a _ _ _ _ _ _ Sm).
destruct(full_site ea eb)eqn:G.
* assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(marked_full_site_misses st ea eb rec ev dst val a(GlR root start C0 Dr Gs _ _ At)(EsR root start Es _ _ At)G Ev R B D Vv(or_introl Bl)).
* apply Bool.negb_true_iff in K.
exact(proj1 ResLA ea eb st dst val Aa G K D Vv a La).
+ apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
* injection E as <- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L Cn).
* pose proof(DR Off _ _(reached_child _ _ _ _ _ _ At(seq_left_run p1 p2 st))(av_child _ _ _ _ _ _ _ Aa(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H))K1 I Logic.I _ _ L(or_introl eq_refl))as Iu.
exact(low_trans _ _ _(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply no_enter_nc;intros ? ? H;exact H) K2 Iu Logic.I _ _ E Cn)(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ L(or_introl eq_refl))).
+ apply Bool.andb_true_iff in K as(K1 & K2).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as <- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply no_enter_nc;intros ? ? H;exact H) K2 I Logic.I _ _ E Cn)].
+ destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K & Kh);apply Bool.andb_true_iff in K as(K & Which);apply Bool.andb_true_iff in K as(K & Ncm);apply Bool.andb_true_iff in K as(Dl & _);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
* destruct(negb _)eqn:Sh in E;[injection E as <- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Lu.
destruct d as[[[] xx]|];cbn [dst_local] in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[exact Lu|noc Cn].
-- injection E as <- <-;exact Lu.
* destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++ apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;noc Cn].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Lu.
pose proof(callee_frame_inv _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(low_trans _ _ _(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply no_enter_handler) Khb ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ E Cn)Lu).
++ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te & _);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+ dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
* apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Sh1 & Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(callee_frame_inv _ st _ [] b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu & Sp).
destruct I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct O as(fp & sp & Fg & Sg & _ & Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold has_word;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(low_trans _ _ _(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont) Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Ph1 _ _ Tail Cn)Lu).
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))).
* apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(Which & Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:disp_fn f=true \/neutral_call_ok f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
-- destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(callee_frame_inv _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
exact(low_trans _ _ _(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont) Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ Tail Cn)Lu).
-- injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as <- _;noc Cn);destruct(_ && _)%bool;injection E as _ <-;lsame.
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as _ <-;lsame.
- destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);apply Bool.andb_true_iff in K as(K & Na);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(callee_frame_inv _ st _ [] b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(nullary_mark_read st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu & Fp).
destruct Ph as(rec & c & Hc & Cc & Sp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & _);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1 & _).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold has_word in *;cbn [set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(low_trans _ _ _(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont) Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Ph2 _ _ Tail Cn)Lu).
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(Callee _ [] b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity) Bb(or_intror(ex_intro _ v eq_refl))).
- destruct p;cbn [disp_ok] in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K & Kq);apply Bool.andb_true_iff in K as(K & Nc);
apply Bool.andb_true_iff in K as(Km & Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(child_message_callee st l b ls rt Cs Entry)as Hb.
assert(RCM:residual_marked b(set_locals ls(dec_clock st)) /\residual_low low b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
pose proof I as(rec'' & ev'' & P'' & fp'' & sp'' & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
destruct(ArenaCM _ st l Aa(conj eq_refl eq_refl))as(hp & fp & sp & (_ & Fa & _) & Oa).
rewrite Fp in Fa;injection Fa as <-;unfold ordered_arenas in Oa.
split;[exact(cm_residual st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le)|exact(cm_residual_low st l b ls rt c fv Cs Entry Sp Fp Ord ltac:(lia))]. }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as <- _;noc Cn).
+ destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(neutral_callee_low _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb)as Lu.
pose proof(neutral_callee_inv root start base oev ocont C0 Dr Gs Es _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj1 RCM)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec & c & fv & Hc & Hv & Cc & Sp & Fp & Le).
destruct I as(rec' & ev & P & O);destruct O as(fp & sp & Fg & Sg & Ord & _);rewrite Fp in Fg;injection Fg as <-;rewrite Sp in Sg;injection Sg as <-.
subst b.
destruct(child_message_globals(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m & -> & Lv & Lm & Gu).
destruct launch_keys as(K1 & K2 & K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold launch_at,has_word in *;cbn [set_var set_locals locals globals];rewrite Gu;cbn [set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|
split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(low_trans _ _ _(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply no_enter_cont)Kq ltac:(refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity)Ph3 _ _ Tail Cn)Lu).
+ injection E as <- <-;destruct Cn as[D|[(v & D)|(v & D)]];try discriminate D.
injection D as -> ->;exact(neutral_callee_low _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb).
- destruct p;cbn [disp_ok] in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;
destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs & La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply no_enter_nc;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+ injection E as <- <-;exact(start_tail_low st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+ pose proof(start_tail_low st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Lu.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval u1 e);[|injection E as <- _;noc Cn];destruct(_<=?_);injection E as <- <-;[exact Lu|noc Cn].
Qed.
End DispLow.
End Qzffb.

Module Qzffc.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz6d1 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f.
Import Parameters.
Import alignment.
Import Qzef4 Qzff1.
Import Qzfce Qzeed Qz441 Qzff7 Qzff8 Qz2f4.
Section LoopLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Local Opaque rf_loop rf_disp rf_fin.
Lemma pop_branch_low(y u:state 64 F) rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->marked_placement y base oev ocont rec ev ->
scratch_order(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->low_kept low u y.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_ & _ & _ & _ & Fh & Dh & Xh & _ & _ & _ & _ & _ & Sh0 & Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y |+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",rf_handler "err2"))))(strlit "finish_child")[])y0)
by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(path_code _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn [evaluate_body extra.OPT_MMAP] in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists [];auto).
assert(Eb:b=function_body guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,finish_child_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(call_lift root start y0 _ _ [] _ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(entry_good_locals size_good guest_sizes_good y0 _ [] _ ls rt Cy0 L)as(Gf & Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w /\reached_av W root start q w).
assert(ClF:reach_closed RrF fs_ok)by(apply av_closed;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(av_step_call W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(function_body guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->frame_neutral q=true ->excludes_site sp_unsafe neutral q=true ->check_live false q=true ->directly_safe q ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->scratch_order(w2n rc)(globals w) ->residual_marked q w)
by(intros zq zw zr ZH;exact(fragment_marked W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(callee_low_fam root start low W ResLA LSum _ y0 _ [] _ ls rt R0a Cy0(conj eq_refl eq_refl)Entry ltac:(vm_compute;reflexivity)Wfc)as ResLF.
assert(Pe:marked_placement(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(placement_same_marked y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:scratch_order(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(function_body guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as <-.
pose proof(marked_finish_child_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev & parent & Pz & Oz & _ & Lz).
intros a La;exact(Lz a La).
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_ && _)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' & ev' & Pz & Oz & Lz).
assert(Rh:reached root start(rf_handler "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))
by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
pose proof(path_code _ _ C0 _ _ Rh)as Ch.
assert(Xch:excludes_site(w_call cm_w)cm_allowed(rf_handler "err2")=true)by(vm_compute;reflexivity).
pose proof(fragment_low_fam root start low W ResLA LSum _ _ Rha Ch Xch)as ResLH.
assert(Ih:frame_inv base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(placement_same_marked z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(frag_low low LowH(rf_handler "err2")_ _ z(rf_handler "err2")None base oev ocont rec' ev' Ch(reached_checked root start _ _ C0 Qr Rh)(reached_root _ _)Fh Dh Xh
(GlR root start C0 Dr Gs _ _ Rh)(EsR root start Es _ _ Rh)(placement_same_marked z1(set_var(strlit "err2")exn(set_locals(locals y0)z1))_ _ _ _ _ eq_refl eq_refl Pz)ResLH B)as Lh2.
intros a La;exact(eq_trans(Lh2 a La)(Lz a La)).
Qed.
Lemma rf_iter_low(s u:state 64 F):reached root start rf_loop s ->reached_av W root start rf_loop s ->frame_inv base oev ocont s ->evaluate(rf_loop,s)=(None,u) ->low_kept low u s.
Proof.
intros R Ra I E;destruct run_frames_shape as(_ & Hl & Hf).
destruct rf_checks as(Kd & Ne & Nh & Kgo & Fh & Dh & Xh & Fe & De & Xe & Se & Le & Sh0 & Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq rf_disp rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s |+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq rf_disp rf_fin)s1)
by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:frame_inv base oev ocont s1)by(refine(frame_inv_same base oev ocont s _ _ _ I);reflexivity).
pose proof(seq_cases _ _ _ _ _ B)as H;destruct H as[(r' & Er & _)|(y1 & A1 & B2)];[discriminate Er|].
assert(Rd:reached root start rf_disp s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(disp_run root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(rf_disp,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(disp_low root start base oev ocont low LowH C0 Dr Gs Es LowH8 W Wn Wd Wfs Wsc Tab ResA MSum ResLA LSum ArenaCM Arena Sites(rf_disp,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Ly1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:low_kept low u1 y1).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(seq_cases _ _ _ _ _ B2)as H;destruct H as[(r' & Er & Sk)|(y1' & Sk & B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn [evaluate_body] in Sk;injection Sk as <-.
assert(Rb2:reached root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq rf_epilogue(If rf_exit_guard rf_exit rf_pop))y1)
by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(seq_cases _ _ _ _ _ B3)as H;destruct H as[(r' & Er & _)|(y2 & A2 & B4)];[discriminate Er|].
assert(Re:reached root start rf_epilogue y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(path_code _ _ C0 _ _ Re)as Ce.
assert(Xce:excludes_site(w_call cm_w)cm_allowed rf_epilogue=true)by(vm_compute;reflexivity).
pose proof(fragment_low_fam root start low W ResLA LSum _ _ Rea Ce Xce)as ResLE.
destruct Iy1 as(rec1 & ev1 & P1 & O1).
pose proof(frag_low low LowH rf_epilogue y1 y1 y2 rf_epilogue None base oev ocont rec1 ev1 Ce(reached_checked root start _ _ C0 Qr Re)(reached_root _ _)Fe De Xe
(GlR root start C0 Dr Gs _ _ Re)(EsR root start Es _ _ Re)P1 ResLE A2)as Ly2.
pose proof(frag_inv root start base oev ocont C0 Qr Dr Gs Es W Wn Tab ResA MSum _ _ _ None Re Rea Xce Fe De Xe Se Le(call_direct _ _ None None eq_refl(fun _ _=>eq_refl))(ex_intro _ rec1(ex_intro _ ev1(conj P1 O1)))A2 Logic.I)as Iy2.
assert(Rx:reached root start(If rf_exit_guard rf_exit rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec & ev & P2 & O2).
pose proof P2 as(Ev2 & Cc2 & Ch2 & B0 & _).
rewrite evaluate_eqn in B4;cbn [evaluate_body] in B4.
destruct(eval y2 rf_exit_guard)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ rf_exit rf_pop _ _ G2)as Step2.
unfold rf_exit_guard in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k & z0 & Lk & Z0 & Wv).
cbn [eval] in Z0;injection Z0 as <-.
destruct(load_scalar_word _ _ _ _(global_increment_eval y2 _ _ (n2w 16) Cc2)Lk)as(k' & Ek & Kc);injection Ek as <-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+ (* exit: memory unchanged *)
unfold rf_exit in B4.
pose proof(seq_cases _ _ _ _ _ B4)as H;destruct H as[(r' & Er & _)|(z1 & X1 & B5)];[discriminate Er|].
pose proof(seq_cases _ _ _ _ _ B5)as H;destruct H as[(r' & Er & _)|(z2 & X2 & X3)];[discriminate Er|].
destruct(global_assign_effect _ _ _ _ X1)as(v1 & _ & ->);destruct(global_assign_effect _ _ _ _ X2)as(v2 & _ & ->).
rewrite evaluate_eqn in X3;cbn [evaluate_body eval] in X3;destruct(is_valid_value _ _ _ _);[injection X3 as <-|discriminate X3].
intros a La;exact(Ly2 a La).
+ pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(framed_base_kind y2 base base ev(marked_framed y2 base base ev Ch2))as K16.
unfold gas_cell in K16;rewrite Kc in K16;injection K16 as ->.
cbn [word_cmp] in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
intros a La;rewrite(pop_branch_low y2 u1 rec ev Rp Rpa P2 O2 NB B4 a La);exact(Ly2 a La).
- rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;injection B2 as <-;intros a La;reflexivity. }
intros a La;change(memory u1 a=memory s a);rewrite(Fin a La);exact(Ly1 a La).
Qed.
Theorem rf_while_low(x:prog 64*state 64 F):fst x=While rf_guard rf_loop ->reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->
frame_inv base oev ocont(snd x) ->(exists w,FLOOKUP(locals(snd x))go_key=Some(ValWord w) /\ w<>n2w 0) ->
forall t,evaluate x=(None,t) ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros -> R Ra I(w & Gw & Nz)t E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold rf_guard at 1 in E;cbn [eval] in E;unfold go_key in Gw;rewrite Gw in E;cbn in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;contradiction).
rewrite Bw in E;cbn [negb] in E.
assert(G:eval st rf_guard=Some(ValWord(n2w 1))).
{ unfold rf_guard;cbn [eval];rewrite Gw;cbn;rewrite Bw;reflexivity. }
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
destruct(evaluate(rf_loop,dec_clock st))as[o u]eqn:B.
assert(N1:n2w 1<>(n2w 0:word 64))by(intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
assert(Rb:reached root start rf_loop(dec_clock st))by(eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G N1 C)]).
pose proof(av_child W _ _ _ _ _ _ Ra(while_body_run _ _ _ _ G N1 C))as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(no_bc_sound(rf_loop,dec_clock st)rf_loop_no_bc o u B)as(NB & NC).
destruct o as[res|].
- destruct res;try contradiction;discriminate E.
- assert(Iu0:frame_inv base oev ocont(dec_clock st))by(refine(frame_inv_same base oev ocont st _ _ _ I);reflexivity).
pose proof(rf_iter_low _ u Rb Rba Iu0 B)as Lu.
destruct(rf_iter root start base oev ocont C0 Ms Qr Dr Gs Es W Wn Wd Wfs Wsc Wl Tab ResA MSum Sites _ u Rb Rba Iu0 B)as[(Iu & Gu)|(Ev & Cc & Gu)].
+ assert(Gu':FLOOKUP(locals u)go_key=Some(ValWord w))by(rewrite Gu;exact Gw).
pose proof(av_child W _ _ _ _ _ _ Ra(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))as Rna;specialize(Rna ltac:(wstep Wl)).
pose proof(IH(While rf_guard rf_loop,u)(child_decreases _ _ _ _(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))eq_refl
(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))Rna Iu(ex_intro _ w(conj Gu' Nz))t E)as Lt.
intros a La;rewrite(Lt a La);exact(Lu a La).
+ rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
unfold rf_guard at 1 in E;cbn [eval] in E;unfold go_key in Gu;rewrite Gu in E;cbn in E.
injection E as <-;exact Lu.
Qed.
End LoopLow.
End Qzffc.

Module Qzffd.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198.
Import Parameters.
(* process_message: the kind-0 base push, depth0_prepare under try/catch (whose handler may
   halt the frame and return), the cur_cont+24 record store, frame_start and run_frames. Every
   returning run keeps the low cells. Step lemmas peel one statement off a returning sequence
   while keeping the frame invariant and the low cells. *)
Definition pm_after_open:=match function_body guestFn_process_message with
Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ c))))=>c | _=>panLang.Skip end.
Definition pm_guard:=match function_body guestFn_process_message with Seq g _=>g | _=>panLang.Skip end.
Definition pm_depth:=match pm_after_open with Seq _(Seq d _)=>d | _=>panLang.Skip end.
Definition pm_rest:=match pm_after_open with Seq _(Seq _(Seq _ r))=>r | _=>panLang.Skip end.
Definition pm_try:=match pm_depth with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ t)))_=>t | _=>panLang.Skip end.
Definition pm_handler:=match pm_try with panLang.Call(Some(_,Some(_,(_,h))))_ _=>h | _=>panLang.Skip end.
Definition pm_perr1:=match pm_handler with Seq(If _ a _)_=>a | _=>panLang.Skip end.
Definition pm_htail:=match pm_handler with Seq _ b=>b | _=>panLang.Skip end.
Definition ldl(k:string)(o:N):exp 64:=panLang.Load One(increment(strlit k)(n2w o)).
Definition pcall(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(None,None))(strlit f)args.
Example pm_shape:
function_body guestFn_process_message=Seq pm_guard(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)))) /\
pm_after_open=Seq panLang.Skip(Seq pm_depth(Seq panLang.Skip pm_rest)) /\
pm_depth=If(panLang.Cmp Equal(ldl "msg" 128)(panLang.Const(n2w 0)))(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]
(Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))panLang.Skip /\
pm_try=panLang.Call(Some(None,Some(evm_tag,(strlit "perr",pm_handler))))(strlit "depth0_prepare")[] /\
pm_handler=Seq(If(panLang.Cmp Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)))pm_perr1 panLang.Skip)pm_htail /\
pm_htail=Seq(pcall "state_restore"[Var Local(strlit "prep_snapshot")])(Seq(panLang.Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 200)])(panLang.Const(n2w 0)))(Seq(pcall "refill_frame_state_gas" [])
(Seq(pcall "frame_halt"[Var Local(strlit "perr")])(Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))
(Seq(Assign Global(strlit "cur_cont")(Var Local(strlit "parent_cont")))(panLang.Return(Var Local(strlit "child"))))))))) /\
pm_rest=DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq(panLang.Store(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 24)])(Var Local(strlit "snapshot")))
(Seq(pcall "frame_start" [])(Seq(pcall "run_frames" [])(panLang.Return(Var Local(strlit "child")))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_checks:
neutral_call_ok(strlit "state_snapshot")[]=true /\neutral_call_ok(strlit "depth0_prepare")[]=true /\
neutral_call_ok(strlit "state_restore")[Var Local(strlit "prep_snapshot")]=true /\neutral_call_ok(strlit "refill_frame_state_gas")[]=true /\
neutral_call_ok(strlit "frame_halt")[Var Local(strlit "perr")]=true /\neutral_call_ok(strlit "frame_start")[]=true /\
no_return pm_guard=true /\no_return pm_perr1=true /\no_return(While rf_guard rf_loop)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_guard_shape:pm_guard=If(panLang.Cmp Lower(panLang.Const(n2w 1024))(ldl "msg" 128))(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma base_marked_gen {F}(s:state 64 F) b r ev:framed_chain s b r ev ->r=b ->marked_chain s b r ev.
Proof.
intros Ch;pose proof(framed_base_kind s b r ev Ch)as K0.
destruct Ch as[ev' B R K|r e pa pr kd B R P V K Nz Gap Tl];intros Eq;[exact(marked_base s b ev' B R K)|].
exfalso;subst r;rewrite K0 in K;injection K as <-;apply Nz;reflexivity.
Qed.
Lemma base_marked {F}(s:state 64 F) b ev:framed_chain s b b ev ->marked_chain s b b ev.
Proof. intros Ch;exact(base_marked_gen s b b ev Ch eq_refl). Qed.
Fixpoint ends_out(p:prog 64):bool:=match p with Seq _ b=>ends_out b | panLang.Return _|Raise _ _=>true | _=>false end.
Lemma ends_out_sound {F} p(s t:state 64 F):ends_out p=true ->evaluate(p,s)<>(None,t).
Proof.
revert s t;induction p;intros s0 t0 K E;cbn [ends_out] in K;try discriminate K.
- destruct(seq_cases _ _ _ _ _ E)as[(r' & D & _)|(u & _ & E2)];[discriminate D|exact(IHp2 _ _ K E2)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Example pm_ends:ends_out pm_perr1=true /\ends_out pm_htail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qzef4 Qzff1.
Import Qzfce Qzeed Qz441 Qzffb Qzffc Qz2f4.
Section PM.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=guest_table.
Hypothesis Ms:mapped start.
Hypothesis Qr:checked_writes root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Es:empty_shaped start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,disp_fn g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis MSum:marked_sum W root start.
Hypothesis ResLA:residual_low_av W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->forall a,low a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->calls_here p(strlit "child_message")args ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v.
Lemma pm_callee base oev ocont p(y:state 64 F) f args pc ls rt o u:reached_av W root start p y ->calls_here p f args ->
neutral_call_ok f args=true ->cm_w f=false ->entry_call y f args pc ls rt ->frame_inv base oev ocont y ->
evaluate(pc,set_locals ls(dec_clock y))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->frame_inv base oev ocont u /\low_kept low u y.
Proof.
intros Ra Here Ok Ncm Entry I Run Out.
pose proof(av_reached _ _ _ _ _ Ra)as R;pose proof(path_code _ _ C0 _ _ R)as C.
assert(N:neutral f=true)by(unfold neutral_call_ok in Ok;apply Bool.andb_true_iff in Ok as(Xc & _);cbn [excludes_site plain_call] in Xc;apply Bool.andb_true_iff in Xc as(_ & Xc);exact Xc).
assert(ResC:residual_marked pc(set_locals ls(dec_clock y))).
{ pose proof I as(rec & ev & P & O);pose proof P as(_ & Cc & _).
destruct(W f)eqn:Wf.
- exact(w_call_marked W root start C0 Wn MSum p y f args pc ls rt rec Ra Wf Here Entry Cc O).
- pose proof Ok as Ok';unfold neutral_call_ok in Ok';apply Bool.andb_true_iff in Ok' as(Xc & Lc).
exact(callee_marked_tr W root start p(plain_call f args)y f args pc ls rt rec C0 Wn Tab ResA MSum Ra Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(plain_direct f args)Cc O). }
split.
- exact(neutral_callee_inv root start base oev ocont C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I ResC Run Out).
- exact(neutral_callee_low root start base oev ocont low LowH C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I(callee_low_any root start low W ResLA LSum p y f args pc ls rt Ra C Here Entry N Ncm)Run).
Qed.
Lemma call_normal(y z:state 64 F) f args vs pc ls sh v:extra.OPT_MMAP(eval y)args=Some vs ->lookup_code(code y)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
evaluate(panLang.Call(Some(None,None))f args,y)=(None,set_locals(locals y)z) ->
clock y<>0 /\shape_of v=sh.
Proof.
intros A L B N;rewrite evaluate_eqn in N;cbn [evaluate_body] in N;rewrite A,L in N.
destruct(clock y=?0)eqn:Ck;[discriminate N|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate,B in N.
destruct(negb _)eqn:Sh in N;[discriminate N|];apply Bool.negb_false_iff,bool_decide_spec in Sh;exact(conj Ck Sh).
Qed.
Lemma step_call base oev ocont(y t:state 64 F) f args rest v:reached_av W root start(Seq(panLang.Call(Some(None,None))f args)rest)y ->
neutral_call_ok f args=true ->cm_w f=false ->frame_inv base oev ocont y ->evaluate(Seq(panLang.Call(Some(None,None))f args)rest,y)=(Some(panSem.Return v),t) ->
exists y',frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R Ok Ncm I E.
pose proof E as E'.
destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E' A L Cb)as N.
destruct(call_normal y u f args vs pc ls sh value A L Cb N)as(Ck & Sh).
assert(Entry:entry_call y f args pc ls sh)by(exists vs;repeat split;assumption).
assert(Rc:reached_av W root start(panLang.Call(Some(None,None))f args)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(pm_callee base oev ocont _ y f args pc ls sh _ u Rc(conj eq_refl eq_refl)Ok Ncm Entry I Cb(or_introl(ex_intro _ value(conj eq_refl Sh))))as(Iu & Lu).
exists(set_locals(locals y)u);split;[refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ N)|wstep Wl]|exact Rest]].
Qed.
Lemma step_store base oev ocont(y t:state 64 F) e val rest v:reached_av W root start(Seq(panLang.Store e val)rest)y ->
mark_store(panLang.Store e val)=false ->frame_inv base oev ocont y ->evaluate(Seq(panLang.Store e val)rest,y)=(Some(panSem.Return v),t) ->
exists y',frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R K I E.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & S)|(y' & S & Rest)].
{ exfalso;injection Er as <-;rewrite evaluate_eqn in S;cbn [evaluate_body] in S.
repeat match type of S with context[match ?x with _=>_ end]=>destruct x in S end;discriminate S. }
assert(Rs:reached_av W root start(panLang.Store e val)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(store_effect _ _ _ _ S)as(dst & w & m & D & Vv & Sm & ->).
destruct I as(rec & ev & P & O);pose proof P as(Ev & Cc & Chain & _).
destruct(framed_top y _ rec ev(marked_framed y _ rec ev Chain))as(B & Rr).
destruct(frame_record_room ev Rr)as(_ & Lo).
assert(Miss:forall a,(marked_cells rec ev a \/low a) ->misses_words a dst(flatten w)).
{ intros a Where;destruct(full_site e val)eqn:G.
- destruct Where as[Cell|La].
+ exact(marked_full_site_misses y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(av_reached _ _ _ _ _ Rs))(EsR root start Es _ _(av_reached _ _ _ _ _ Rs))G Ev Rr B D Vv(marked_cells_outside rec ev a B Cell)).
+ assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in *;lia).
exact(marked_full_site_misses y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(av_reached _ _ _ _ _ Rs))(EsR root start Es _ _(av_reached _ _ _ _ _ Rs))G Ev Rr B D Vv(or_introl Bl)).
- destruct Where as[Cell|La].
+ exact(proj1 ResA e val y dst w rec ev Rs G K Ev Cc Rr B D Vv a Cell).
+ exact(proj1 ResLA e val y dst w Rs G K D Vv a La). }
exists(set_memory m y);split;[exists rec,ev;split;[|exact O]|split;[|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ S)|wstep Wl]|exact Rest]]].
- apply(marked_placement_keep y _ _ oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn [memory set_memory];exact(misses_words_sound a _ _ _ _ _(Miss a(or_introl Cell))Sm).
- intros a La;cbn [memory set_memory];exact(misses_words_sound a _ _ _ _ _(Miss a(or_intror La))Sm).
Qed.
Lemma assigns_memory(y t:state 64 F) k1 e1 k2 e2 e3 r:evaluate(Seq(Assign Global k1 e1)(Seq(Assign Global k2 e2)(panLang.Return e3)),y)=(r,t) ->
memory t=memory y.
Proof.
intros E;destruct(seq_cases _ _ _ _ _ E)as[(r' & -> & A)|(y1 & A & E2)].
- rewrite evaluate_eqn in A;cbn [evaluate_body] in A;repeat match type of A with context[match ?x with _=>_ end]=>destruct x in A end;injection A as _ <-;reflexivity.
- destruct(global_assign_effect _ _ _ _ A)as(v1 & _ & ->).
destruct(seq_cases _ _ _ _ _ E2)as[(r' & -> & A2)|(y2 & A2 & E3)].
+ rewrite evaluate_eqn in A2;cbn [evaluate_body] in A2;repeat match type of A2 with context[match ?x with _=>_ end]=>destruct x in A2 end;injection A2 as _ <-;reflexivity.
+ destruct(global_assign_effect _ _ _ _ A2)as(v2 & _ & ->).
rewrite evaluate_eqn in E3;cbn [evaluate_body] in E3;repeat match type of E3 with context[match ?x with _=>_ end]=>destruct x in E3 end;injection E3 as _ <-;reflexivity.
Qed.
Lemma step_deccall base oev ocont(y t:state 64 F) x f args q r:reached_av W root start(DecCall x One f args q)y ->
neutral_call_ok f args=true ->cm_w f=false ->frame_inv base oev ocont y ->evaluate(DecCall x One f args q,y)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->
exists y' z,frame_inv base oev ocont y' /\low_kept low y' y /\reached_av W root start q y' /\evaluate(q,y')=(r,z) /\memory t=memory z /\globals t=globals z.
Proof.
intros R Ok Ncm I E Rr.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val| |]|];try(injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D).
destruct(_ && _)%bool eqn:Shp;[|injection E as <- _;destruct Rr as[D|(w0 & D)];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[o z]eqn:Tail;injection E as <- <-.
destruct(pm_callee base oev ocont _ y f args b ls rt _ u R(conj eq_refl eq_refl)Ok Ncm Entry I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as(Iu & Lu).
exists(set_var x val(set_locals(locals y)u)),z;split;[refine(frame_inv_same base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)|apply no_enter_cont]|]].
split;[exact Tail|split;reflexivity].
Qed.
Lemma run_frames_lookup:FLOOKUP guest_table(strlit "run_frames")=Some([],(function_body guestFn_run_frames,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rest_low base oev ocont(y t:state 64 F) v:reached_av W root start pm_rest y ->frame_inv base oev ocont y ->
evaluate(pm_rest,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & _ & _ & Hr);destruct pm_checks as(Ns & _ & _ & _ & _ & Nfs & _ & _ & Nw).
rewrite Hr in E,R.
destruct(step_deccall base oev ocont y t _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity) I E(or_intror(ex_intro _ v eq_refl)))as(y1 & z & I1 & L1 & R1 & E1 & Mt & _).
destruct(step_store base oev ocont y1 z _ _ _ v R1 eq_refl I1 E1)as(y2 & I2 & L2 & R2 & E2).
destruct(step_call base oev ocont y2 z _ _ _ v R2 Nfs ltac:(vm_compute;reflexivity) I2 E2)as(y3 & I3 & L3 & R3 & E3).
pose proof E3 as E3'.
destruct(call_then_return _ _ _ _ _ _ E3)as(vs & pc & ls & sh & value & u & A & L & Cb & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E3' A L Cb)as N.
destruct(call_normal y3 u _ _ vs pc ls sh value A L Cb N)as(Ck & _).
cbn [extra.OPT_MMAP] in A;injection A as <-.
assert(Entry:entry_call y3(strlit "run_frames")[]pc ls sh)by(exists [];repeat split;assumption).
assert(Rc:reached_av W root start(pcall "run_frames"[])y3)by(eapply(av_child W);[exact R3|apply seq_left_run|wstep Wl]).
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ R3))as Cy3.
assert(Pc:pc=function_body guestFn_run_frames).
{ unfold lookup_code in L;rewrite Cy3,run_frames_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
pose proof(call_lift root start y3 _ _ [] _ ls sh (av_reached _ _ _ _ _ Rc)(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(av_child W _ _ _ _ _ _ Rc(called_run _ _ _ _ _ _ _ Entry))as Rba;specialize(Rba ltac:(wstep Wl)).
destruct run_frames_shape as(Hb & _ & _).
rewrite Hb in Cb,Rb,Rba.
destruct(returned_decl_shape _ _ _ _ _ _ _ Cb)as(g & e1 & G & Sg & B1 & ->).
cbn [eval] in G;injection G as <-.
assert(Re1:reached_av W root start(Seq(While rf_guard rf_loop)(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Rba|exact(dec_run(strlit "go")One(panLang.Const(n2w 1))_ (set_locals ls(dec_clock y3))(ValWord(n2w 1))eq_refl Sg)|wstep Wl]).
destruct(seq_cases _ _ _ _ _ B1)as[(r' & Er & Wr)|(wend & Wr & Ret)].
{ exfalso;injection Er as <-;exact(no_return_sound(While rf_guard rf_loop,_)Nw _ _ Wr value eq_refl). }
assert(Rw:reached_av W root start(While rf_guard rf_loop)(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(eapply(av_child W);[exact Re1|apply seq_left_run|wstep Wl]).
destruct I3 as(rec & ev & P3 & O3).
assert(Ie:frame_inv base oev ocont(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))
by(exists rec,ev;split;[refine(placement_same_marked y3 _ _ _ _ _ _ _ _ P3);reflexivity|exact O3]).
assert(Go:exists w,FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))go_key=Some(ValWord w) /\w<>n2w 0).
{ exists(n2w 1);split;[unfold go_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity]|].
intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. }
pose proof(rf_while_low root start base oev ocont low LowH C0 Ms Qr Dr Gs Es LowH8 W Wn Wd Wfs Wsc Wl Tab ResA MSum ResLA LSum ArenaCM Arena(SitesAll base oev ocont)
(While rf_guard rf_loop,_)eq_refl(av_reached _ _ _ _ _ Rw)Rw Ie Go wend Wr)as Lw.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
rewrite evaluate_eqn in Rest;cbn [evaluate_body eval] in Rest;destruct(FLOOKUP _ _)in Rest;[|discriminate Rest];
destruct(_<=?_)in Rest;[injection Rest as _ <-|discriminate Rest].
intros a La;rewrite Mt;cbn [memory empty_locals set_locals].
rewrite(Lw a La);cbn [memory set_var set_locals dec_clock set_clock].
transitivity(memory y3 a);[reflexivity|];rewrite(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma if_skip_none(g:exp 64) p(y u:state 64 F):ends_out p=true ->evaluate(If g p panLang.Skip,y)=(None,u) ->u=y.
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(ends_out_sound p y u K E)|rewrite evaluate_eqn in E;injection E as <-;reflexivity].
Qed.
Lemma if_skip_noreturn(g:exp 64) p(y u:state 64 F) v:no_return p=true ->evaluate(If g p panLang.Skip,y)<>(Some(panSem.Return v),u).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(no_return_sound(p,y)K _ _ E v eq_refl)|rewrite evaluate_eqn in E;discriminate E].
Qed.
Lemma handler_low base oev ocont(y t:state 64 F) v:reached_av W root start pm_handler y ->frame_inv base oev ocont y ->
evaluate(pm_handler,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & _ & Hh & Ht & _);destruct pm_checks as(_ & _ & Nr & Nrf & Nfh & _ & _ & Np & _).
destruct pm_ends as(Ep & _).
rewrite Hh in E,R.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & A)|(y0 & A & E2)].
{ exfalso;injection Er as <-;exact(if_skip_noreturn _ _ _ _ _ Np A). }
pose proof(if_skip_none _ _ _ _ Ep A)as ->.
assert(Rt:reached_av W root start pm_htail y)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ A)|wstep Wl]).
rewrite Ht in E2,Rt.
destruct(step_call base oev ocont y t _ _ _ v Rt Nr ltac:(vm_compute;reflexivity) I E2)as(y1 & I1 & L1 & R1 & E3).
destruct(step_store base oev ocont y1 t _ _ _ v R1 eq_refl I1 E3)as(y2 & I2 & L2 & R2 & E4).
destruct(step_store base oev ocont y2 t _ _ _ v R2 eq_refl I2 E4)as(y3 & I3 & L3 & R3 & E5).
destruct(step_call base oev ocont y3 t _ _ _ v R3 Nrf ltac:(vm_compute;reflexivity) I3 E5)as(y4 & I4 & L4 & R4 & E6).
destruct(step_call base oev ocont y4 t _ _ _ v R4 Nfh ltac:(vm_compute;reflexivity) I4 E6)as(y5 & I5 & L5 & R5 & E7).
pose proof(assigns_memory _ _ _ _ _ _ _ _ E7)as Mt.
intros a La;rewrite Mt,(L5 a La),(L4 a La),(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma dec_peel(x:varname) sh e p(s t:state 64 F) r:evaluate(Dec x sh e p,s)=(r,t) ->r<>Some Error ->
exists val u,eval s e=Some val /\sh=shape_of val /\evaluate(p,set_var x val s)=(r,u) /\t=set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[val|];[|intros E;injection E as <- _;intros D;contradiction].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|intros E;injection E as <- _;intros D;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;intros[= <- <-] _;exists val,u;auto.
Qed.
Definition dlow base oev ocont(r:option(result 64))(u y:state 64 F):=
(r=None ->frame_inv base oev ocont u /\low_kept low u y) /\(forall v,r=Some(panSem.Return v) ->low_kept low u y).
Lemma dlow_other base oev ocont r(u y:state 64 F):r<>None ->(forall v,r<>Some(panSem.Return v)) ->dlow base oev ocont r u y.
Proof. intros A B;split;[intros D;contradiction|intros v D;exfalso;exact(B v D)]. Qed.
Lemma try_low base oev ocont(y u:state 64 F) r:reached_av W root start pm_try y ->frame_inv base oev ocont y ->
evaluate(pm_try,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & _ & Htry & Hh & _);destruct pm_checks as(_ & Nd & _);destruct pm_ends as(_ & Eh).
assert(Ehand:ends_out pm_handler=true)by(rewrite Hh;exact Eh).
rewrite Htry in R,E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(clock y=?0)eqn:Ck;[injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in Ck].
rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y(strlit "depth0_prepare")[]b ls rt)by(exists [];repeat split;assumption).
destruct(evaluate(b,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]).
- destruct(negb _)eqn:Sh in E;[injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]|].
apply Bool.negb_false_iff,bool_decide_spec in Sh;injection E as <- <-.
destruct(pm_callee base oev ocont _ y _ [] b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as(Iz & Lz).
split;[intros _;split;[refine(frame_inv_same base oev ocont z1 _ _ _ Iz);reflexivity|intros a La;exact(Lz a La)]|intros v D;discriminate D].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(FLOOKUP(eshapes y)evm_tag)as[shape|]eqn:Sh;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(pm_callee base oev ocont _ y _ [] b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_intror(ex_intro _ exn eq_refl)))as(Iz & Lz).
assert(Rh:reached_av W root start pm_handler(set_var(strlit "perr")exn(set_locals(locals y)z1)))
by(eapply(av_child W);[exact R|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)|wstep Wl]).
assert(Ih:frame_inv base oev ocont(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(refine(frame_inv_same base oev ocont z1 _ _ _ Iz);reflexivity).
split;[intros ->;exfalso;exact(ends_out_sound _ _ _ Ehand E)|].
intros v ->;intros a La;rewrite(handler_low base oev ocont _ _ v Rh Ih E a La);exact(Lz a La).
Qed.
Lemma then_low base oev ocont(y u:state 64 F) r:
reached_av W root start(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))y ->
frame_inv base oev ocont y ->
evaluate(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)),y)=(r,u) ->
dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_checks as(Ns & _).
assert(Rok:r=None \/(exists v,r=Some(panSem.Return v)) \/((r<>None) /\forall v,r<>Some(panSem.Return v))).
{ destruct r as[[| | | |v| |]|];try(right;right;split;[discriminate 1|intros v' D;discriminate D]);[right;left;exists v;reflexivity|left;reflexivity]. }
destruct Rok as[Rn|[Rr|(Nn & Nr)]];[| |exact(dlow_other _ _ _ r u y Nn Nr)].
all:assert(Rc:r=None \/exists v,r=Some(panSem.Return v))by(first[left;exact Rn|right;exact Rr]).
all:destruct(step_deccall base oev ocont y u _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity) I E Rc)as(y1 & z & I1 & L1 & Rq & Eq & Mu & Gu).
all:assert(NE:r<>Some Error)by(destruct Rc as[->|(v & ->)];discriminate).
all:destruct(dec_peel _ _ _ _ _ _ _ Eq NE)as(v1 & z1 & V1 & S1 & Eq1 & Ez).
all:destruct(dec_peel _ _ _ _ _ _ _ Eq1 NE)as(v2 & z2 & V2 & S2 & Eq2 & Ez1).
all:assert(R2:reached_av W root start pm_try(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))
by(eapply(av_child W);[eapply(av_child W);[exact Rq|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
all:assert(I2:frame_inv base oev ocont(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(refine(frame_inv_same base oev ocont y1 _ _ _ I1);reflexivity).
all:destruct(try_low base oev ocont _ _ r R2 I2 Eq2)as(Fn & Fr).
all:split;[intros Dn;destruct(Fn Dn)as(Iz & Lz);split;[refine(frame_inv_same base oev ocont z2 _ _ _ Iz);[rewrite Mu,Ez,Ez1;reflexivity|rewrite Gu,Ez,Ez1;reflexivity]|]
|intros v' Dv;pose proof(Fr v' Dv)as Lz].
all:intros a La;rewrite Mu,Ez,Ez1;cbn [memory set_locals];rewrite(Lz a La);exact(L1 a La).
Qed.
Lemma depth_low base oev ocont(y u:state 64 F) r:reached_av W root start pm_depth y ->frame_inv base oev ocont y ->
evaluate(pm_depth,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_ & _ & Hd & _).
rewrite Hd in E,R;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval y _)as[[[w]| | ]|]eqn:G;try(injection E as <- _;apply dlow_other;[discriminate|intros v D;discriminate D]).
lazymatch type of R with reached_av _ _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(av_child W _ _ _ _ _ _ R Step)as RS;specialize(RS ltac:(wstep Wl));exact(then_low base oev ocont y u r RS I E).
- rewrite evaluate_eqn in E;injection E as <- <-;split;[intros _;split;[exact I|intros a _;reflexivity]|intros v D;discriminate D].
Qed.

Import Qz4b7.
Definition pm_open_ready(s:state 64 F):=mapped s /\exists msg hp fp sp len gas bank oev ocont,
has_word s(strlit "msg")msg /\arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) /\
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64 /\
gas_cell s msg 120=panSem.Word len /\gas_cell s msg 40=panSem.Word gas /\gas_cell s msg 48=panSem.Word bank /\empty_word s.
Theorem pm_low(s t:state 64 F) v:reached_av W root start(function_body guestFn_process_message)s ->pm_open_ready s ->
evaluate(function_body guestFn_process_message,s)=(Some(panSem.Return v),t) ->low_kept low t s.
Proof.
intros R(Map & msg & hp & fp & sp & len & gas & bank & oev & ocont & Hm & Ap & Oa & Ev & Cc & Place & Room & Len & Gas & Bank & Ew) E.
destruct pm_shape as(Hb & Ha & _);destruct pm_checks as(_ & _ & _ & _ & _ & _ & Ng & _).
rewrite Hb in E,R.
destruct(seq_cases _ _ _ _ _ E)as[(r' & Er & G)|(g1 & G & E1)].
{ exfalso;injection Er as <-;exact(no_return_sound(pm_guard,s)Ng _ _ G v eq_refl). }
assert(Gg:=G);rewrite pm_guard_shape in G;pose proof(if_skip_none _(Raise evm_tag(panLang.Const(n2w 7)))_ _ eq_refl G)as ->.
assert(R1:reached_av W root start(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open))))s)
by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ Gg)|wstep Wl]).
destruct(seq_cases _ _ _ _ _ E1)as[(r' & Er & Sk)|(g2 & Sk & E2)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(R2:reached_av W root start(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)))s)
by(eapply(av_child W);[exact R1|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
destruct(dec_peel _ _ _ _ _ _ _ E2 ltac:(discriminate))as(v1 & u1 & V1 & S1 & E3 & ->).
destruct(dec_peel _ _ _ _ _ _ _ E3 ltac:(discriminate))as(v2 & u2 & V2 & S2 & E4 & ->).
set(s3:=set_var(strlit "parent_cont")v2(set_var(strlit "parent")v1 s))in E4.
assert(R3:reached_av W root start(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]pm_after_open)s3)
by(eapply(av_child W);[eapply(av_child W);[exact R2|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
assert(Hm3:has_word s3(strlit "msg")msg)by(unfold s3;apply has_word_other;[apply has_word_other;[exact Hm|discriminate]|discriminate]).
assert(Aa:extra.OPT_MMAP(eval s3)[Var Local(strlit "msg");panLang.Const(n2w 0)]=Some[ValWord msg;ValWord(n2w 0)])
by(cbn [extra.OPT_MMAP eval];unfold has_word in Hm3;rewrite Hm3;reflexivity).
rewrite evaluate_eqn in E4;cbn [evaluate_body] in E4;rewrite Aa in E4.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ R3))as C3.
destruct(lookup_code(code s3)(strlit "frame_open")[ValWord msg;ValWord(n2w 0)])as[[b[ls rt]]|]eqn:L;[|discriminate E4].
destruct(clock s3=?0)eqn:Ck;[discriminate E4|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E4.
assert(Entry:entry_call s3(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]b ls rt)
by(exists[ValWord msg;ValWord(n2w 0)];split;[exact Aa|split;assumption]).
unfold lookup_code in L;rewrite C3,frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of E4 with context[evaluate(?pb,?st)]=>set(fe:=st)in E4;set(fb:=pb)in E4 end.
destruct(evaluate(fb,fe))as[o1 z1]eqn:Bo.
change(evaluate(function_body guestFn_frame_open,fe)=(o1,z1))in Bo.
destruct o1 as[[| | | |cv| |]|];try discriminate E4.
destruct(_ && _)%bool eqn:Shp in E4;[|discriminate E4];apply Bool.andb_true_iff in Shp as[Sa Sb];apply bool_decide_spec in Sa,Sb.
destruct(evaluate(pm_after_open,_))as[o z]eqn:Ea;injection E4 as -> <-.
assert(Kf:has_word fe(strlit "kind")(n2w 0) /\has_word fe(strlit "msg")msg).
{ split;unfold has_word,fe;cbn [set_locals locals].
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 0)));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mf:mapped fe)by exact(path_mapped _ _ _ _ Ms(call_lift root start s3 _ _ _ _ _ _ (av_reached _ _ _ _ _ R3)(conj eq_refl eq_refl)Entry _ _(reached_root _ _))).
destruct Ap as(Hh & Hf & Hs).
pose proof(returned_frame_open_length fe z1 oev msg fp sp len _ Mf Ev (proj2 Kf) Hf Hs ltac:(unfold ordered_arenas in Oa;lia) Place Room Len Bo)as Fit.
destruct(stack_base_push fe z1 oev ocont msg fp sp len gas bank _ Mf Ev Cc(proj1 Kf)(proj2 Kf)Hf Hs
ltac:(unfold ordered_arenas in Oa;lia)ltac:(unfold ordered_arenas in Oa;lia)ltac:(unfold ordered_arenas in Oa;lia)Place Room Len Fit Gas Bank Ew Bo)
as(child & rec & Ecv & _ & Pz).
pose proof(opening_heap_frame fe z1 oev(n2w 0)msg hp fp sp _ Mf Ew(conj Hh(conj Hf Hs))Oa Place Room
ltac:(unfold load_table;change(memory fe(msg+n2w 120)%w)with(gas_cell s msg 120);rewrite Len;exact Fit)
Ev(ex_intro _ ocont Cc)(proj1 Kf)(proj2 Kf)Bo)as Hop.
destruct Hop as(_ & Lop & _).
destruct(frame_open_record_order fe z1 _(proj1 Mf)Bo)as(_ & (rec' & Rc & So)).
pose proof Pz as(Evz & Ccz & Chz & O0z & O8z).
rewrite Ccz in Rc;injection Rc as <-.
set(c0:=set_var(strlit "child")cv(set_locals(locals s3)z1))in Ea.
assert(I0:frame_inv rec oev ocont c0).
{ exists rec,child;split;[|exact So].
exact(placement_same_marked z1 c0 _ _ _ _ _ eq_refl eq_refl(conj Evz(conj Ccz(conj(base_marked z1 rec child Chz)(conj O0z O8z))))). }
assert(L0:low_kept low c0 s).
{ intros a La;change(memory z1 a=memory s a);exact(Lop a(LowH a La)). }
assert(Rc0:reached_av W root start pm_after_open c0)by(eapply(av_child W);[exact R3|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bo Sa Sb)|wstep Wl]).
rewrite Ha in Ea,Rc0.
destruct(seq_cases _ _ _ _ _ Ea)as[(r' & Er & Sk)|(c1 & Sk & Ea1)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rd:reached_av W root start pm_depth c0)
by(eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|apply seq_left_run|wstep Wl]).
assert(Lz:low_kept low z c0).
{ destruct(seq_cases _ _ _ _ _ Ea1)as[(r' & Er & D)|(d & D & Ea2)].
- injection Er as <-;exact(proj2(depth_low rec oev ocont c0 z _ Rd I0 D)v eq_refl).
- destruct(proj1(depth_low rec oev ocont c0 d None Rd I0 D)eq_refl)as(Id & Ld).
destruct(seq_cases _ _ _ _ _ Ea2)as[(r' & Er & Sk)|(d1 & Sk & Ea3)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Rr:reached_av W root start pm_rest d)
by(eapply(av_child W);[eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|exact(seq_right_run _ _ _ _ D)|wstep Wl]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
intros a La;rewrite(rest_low rec oev ocont d z v Rr Id Ea3 a La);exact(Ld a La). }
intros a La;cbn [memory set_locals];rewrite(Lz a La);exact(L0 a La).
Qed.
End PM.
End Qzffd.

Module Qzffe.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0.
Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198 Qzffd Qzfec Qz3a5.
Import Parameters.
Import Qzef4 Qzff1.
Import Qzfce Qzeed Qz441 Qzff5 Qz2f4.
(* The writer family at the process level: the 16 names of w_names. *)
Lemma in_wn_neutral g:in_wn g=true ->neutral g=true.
Proof.
unfold in_wn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold w_names in I;cbn [List.map List.In] in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Lemma in_wn_disp g:disp_fn g=true ->in_wn g=false.
Proof.
unfold disp_fn;intro H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst h.
unfold disp_names in I;cbn [List.map List.In] in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Example in_wn_facts:in_wn(strlit "frame_start")=false /\in_wn(strlit "start_child")=false /\
forallb(excluded_entry(w_call in_wn)arena_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Marked obligations: residual outside the family and family summaries under scratch_order.
   Low obligations: residual outside the family and summaries at non-child_message family calls. *)
Definition marked_w {F}(pc:prog 64)(e:state 64 F):=residual_marked_av in_wn pc e /\marked_sum in_wn pc e.
Definition low_w {F}(pc:prog 64)(e:state 64 F)(a:word 64):=residual_low_av in_wn(fun x=>x=a)pc e /\
(forall p s g args q ls rt,reached_av in_wn pc e p s ->in_wn g=true ->cm_w g=false ->calls_here p g args ->
entry_call s g args q ls rt ->table_writes_separate q(set_locals ls(dec_clock s))a).
(* The receipt record word: low := {a} for the protected a = bo+off. A process_message call kept
   by pm_low leaves a unchanged; its obligations are stated for the callee run itself, rooted at
   the callee body and its entry state. *)
Definition process_run_ready {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
mapped e /\empty_shaped e /\w2n a+8<=scratchStart /\
marked_w pc e /\low_w pc e a /\
(forall q u,reached pc e(Seq q after_open)u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp) /\
(forall p s args,reached_av in_wn pc e p s ->calls_here p(strlit "child_message")args ->exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp) /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v) /\
pm_open_ready e.
Lemma process_message_lookup:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(function_body guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem process_message_word {F}(st u:state 64 F) args pc ls sh v(a:word 64):code st=guest_table ->
entry_call st(strlit "process_message")args pc ls sh ->process_run_ready pc(set_locals ls(dec_clock st))a ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a.
Proof.
intros C Entry(Me & Ee & Low & (Res & MS) & (ResL & LS) & Arena & ArenaCM & Sites & Ready)Run.
destruct in_wn_facts as(Wfs & Wsc & Tab).
pose proof Entry as(vs & _ & L & _).
pose proof(entry_good_locals size_good guest_sizes_good st _ vs pc ls sh C L)as(Gl & Dg).
pose proof(checked_callee st _ args pc ls sh C Entry)as Qc.
assert(Pc:pc=function_body guestFn_process_message).
{ unfold lookup_code in L;rewrite C,process_message_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst pc.
assert(LowH:forall x,x=a ->w2n x<scratchStart)by(intros x ->;lia).
assert(LowH8:forall x,x=a ->w2n x+8<=scratchStart)by(intros x ->;exact Low).
exact(pm_low _(set_locals ls(dec_clock st))(fun x=>x=a)LowH C Me Qc Dg Gl Ee LowH8 in_wn in_wn_neutral in_wn_disp Wfs Wsc(fun g H=>H)Tab Res MS ResL
ltac:(intros ? ? ? ? ? ? ? A Wg Nc H En x ->;exact(LS _ _ _ _ _ _ _ A Wg Nc H En))ArenaCM Arena Sites _ u v(av_root _ _ _)Ready Run a eq_refl).
Qed.
(* top_message_run_frames_at for a matched wrapper entry: the process_message calls are
   discharged by process_message_word from their per-call readiness; the
   process_create_message calls stay an explicit premise. *)
End Qzffe.

Module Qzfff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Import Qz4cf Qz2b2 Qz131.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4 Qz4b.
Import Qz6d6 Qz39b Qz638 Qz1d Qz5d5 Qz2f0 Qz22 Qz63c Qz63b.
Import SourceSemantics Parameters.
Import alignment.
Import Qz4d0 Qz50 Qz19d Qz162 Qz4cb Qz437 Qz39b.
Import ffi.
Import Qz4d2 Qz4be Qz4d1 Qz9d3 Qzd87 Qz4d6 Qz4d5 Qz4da.
Import Qzd88 Qz34b Qzfec Qz31f.
Open Scope N_scope.
(* In the message wrapper the only lexical path to a process_create_message call is to_create,
   through the routing If. When the message's target cell msg+24 holds a word >= sourceBase at
   entry, the guard is 0 there, so no top-level reached state calls process_create_message. *)
Fixpoint lex(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p|d::r=>match descend d p with Some q=>lex r q|None=>None end end.
Fixpoint mark_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then [[]] else [])++match p with
|Seq a b=>map(cons seq_first)(mark_paths mark a)++map(cons seq_second)(mark_paths mark b)
|If _ a b=>map(cons conditional_yes)(mark_paths mark a)++map(cons conditional_no)(mark_paths mark b)
|Dec _ _ _ a=>map(cons declaration_tail)(mark_paths mark a)
|DecCall _ _ _ _ a=>map(cons binding_tail)(mark_paths mark a)
|_=>[] end.
Lemma mark_paths_sound mark ds:forall p q,lex ds p=Some q ->mark q=true ->List.In ds(mark_paths mark p).
Proof.
induction ds as[|d r IH];intros p q L M.
- injection L as E;subst q;destruct p;cbn [mark_paths];rewrite M;left;reflexivity.
- cbn [lex] in L;destruct(descend d p)as[b|]eqn:D;[|discriminate L].
destruct d,p;cbn [descend] in D;try discriminate D;injection D as <-;cbn [mark_paths];apply in_or_app;right;
first[apply in_map;exact(IH _ _ L M)
|apply in_or_app;left;apply in_map;exact(IH _ _ L M)
|apply in_or_app;right;apply in_map;exact(IH _ _ L M)].
Qed.
Section Follow.
Context {F:Type}.
Lemma follows_lex ds:forall p(s:state 64 F) q t,follows_route ds p s q t ->lex ds p=Some q.
Proof.
induction ds as[|d r IH];intros p s q t Fo;[destruct Fo as[-> _];reflexivity|].
destruct Fo as(b & u & D & _ & Rest);cbn [lex];rewrite D;exact(IH _ _ _ _ Rest).
Qed.
Lemma follows_snoc ds:forall p(s:state 64 F) q t d b u,follows_route ds p s q t ->descend d q=Some b ->child_run q t b u ->
follows_route(ds++[d])p s b u.
Proof.
induction ds as[|e r IH];intros p s q t d b u Fo D C.
- destruct Fo as[-> ->];exists b,u;split;[exact D|split;[exact C|split;reflexivity]].
- destruct Fo as(c & v & E & Cv & Rest);exists c,v;split;[exact E|split;[exact Cv|exact(IH _ _ _ _ _ _ _ Rest D C)]].
Qed.
Lemma top_follows root(s:state 64 F) p st:top_reached root s p st ->exists ds,follows_route ds root s p st.
Proof.
induction 1 as[|p q s0 _ IH|p q s0 u _ IH E|g p q s0 w _ IH E|x sh e p s0 val _ IH E Sh|key sh f args q s0 body ls rt val u _ IH En Run S1 S2].
- exists [];split;reflexivity.
- destruct IH as(ds & Fo);exists(ds++[seq_first]);exact(follows_snoc _ _ _ _ _ seq_first _ _ Fo eq_refl(seq_left_run _ _ _)).
- destruct IH as(ds & Fo);exists(ds++[seq_second]);exact(follows_snoc _ _ _ _ _ seq_second _ _ Fo eq_refl(seq_right_run _ _ _ _ E)).
- destruct IH as(ds & Fo);pose proof(branch_run g p q s0 w E)as Br.
destruct(negb(bool_decide(w=n2w 0)));[exists(ds++[conditional_yes]);exact(follows_snoc _ _ _ _ _ conditional_yes _ _ Fo eq_refl Br)|exists(ds++[conditional_no]);exact(follows_snoc _ _ _ _ _ conditional_no _ _ Fo eq_refl Br)].
- destruct IH as(ds & Fo);exists(ds++[declaration_tail]);exact(follows_snoc _ _ _ _ _ declaration_tail _ _ Fo eq_refl(dec_run _ _ _ _ _ _ E Sh)).
- destruct IH as(ds & Fo);exists(ds++[binding_tail]);exact(follows_snoc _ _ _ _ _ binding_tail _ _ Fo eq_refl(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma seq_child(a b c:prog 64)(s u:state 64 F):child_run(Seq a b)s c u ->(c=a /\u=s) \/(c=b /\evaluate(a,s)=(None,u)).
Proof. inversion 1;subst;auto. Qed.
Lemma if_child g(a b c:prog 64)(s u:state 64 F):child_run(If g a b)s c u ->
exists w,eval s g=Some(ValWord w) /\c=(if negb(bool_decide(w=n2w 0))then a else b) /\u=s.
Proof. inversion 1;subst;eauto. Qed.
End Follow.
Definition selects_create(p:prog 64):bool:=match p with
|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_create_message")|_=>false end.
Example create_paths:mark_paths selects_create message_wrapper=[to_create].
Proof. vm_compute;reflexivity. Qed.
Example route_parts:create_branch<>process_call /\If route_guard create_branch process_call<>frame_results.
Proof. split;vm_compute;discriminate. Qed.
Theorem wrapper_create_unreached {F}(en st:state 64 F) msg ptr p args:
code en=guest_table ->has_word en(strlit "msg")msg ->allocated_region en msg ->
gas_cell en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_create_message")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:selects_create p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [selects_create];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite create_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_yes;binding_tail;seq_second])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
destruct(output_prefix_target en u b msg ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & _).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & G & Br & _).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell u _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as <-;rewrite Cu in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End Qzfff.
