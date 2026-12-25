From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0010 ProofBatch0002 ProofBatch0014 ProofBatch0004 ProofBatch0044 ProofBatch0003 ProofBatch0059 ProofBatch0001 ProofBatch0006 ProofBatch0041 ProofBatch0027 ProofBatch0039 ProofBatch0050 ProofBatch0011 ProofBatch0005 ProofBatch0056 ProofBatch0035 ProofBatch0021 ProofBatch0036 ProofBatch0040 ProofBatch0054 ProofBatch0053 ProofBatch0045 ProofBatch0038 ProofBatch0048 ProofBatch0049 ProofBatch0029 ProofBatch0024 ProofBatch0028 ProofBatch0025 ProofBatch0043 ProofBatch0022 ProofBatch0034 ProofBatch0012 ProofBatch0042 ProofBatch0051 ProofBatch0052 ProofBatch0023 ProofBatch0058 ProofBatch0037 ProofBatch0020 ProofBatch0016 ProofBatch0055 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qz1080.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz107a Qz1052.
Import Qz107f Qz107b Qz1055 Qz1079 Qzebc Qz1076 Qz682 Qzdc9 Qz54 Qz670 Qze0.
Lemma index_skipped_or_returned {F} root(start s t:state 64 F)g e p ret:
reached root start(Seq(If g(panLang.Return e)Skip)p)s ->
evaluate(Seq(If g(panLang.Return e)Skip)p,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/(reached root start p s /\evaluate(p,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g(panLang.Return e)Skip,s))as[[z|]u]eqn:E in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E;destruct(negb _)in E;
[pose proof(return_state _ _ _ _ E)as ->;reflexivity|rewrite(evaluate_eqn Skip)in E;discriminate E].
- assert(Eq:u=s).
{ rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E]. }
subst u;right;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ E))|exact Run].
Qed.
Section Prefix.
Context {F:Type}(storage:bool)(root:prog 64)(start:state 64 F)(hp bs bo out:word 64)(r:Qzc08.table_instance)(buf addr:word 64).
Definition in_index (s:state 64 F):=heap_ptr_at s hp /\truncate_row s hp r /\retained_read_row s hp bo out bs r.
Lemma in_index_frame s t:state_frame t=state_frame s ->in_index s ->in_index t.
Proof.
intros Frame(H & L & R);split;[change(heap_ptr_at(state_frame t)hp);now rewrite Frame|split;[exact(truncate_row_frame s t hp r Frame L)|exact(retained_read_row_frame s t hp bo out bs r Frame R)]].
Qed.






Context (M:mapped start)(Fit:w2n buf+64<=dimword 64)(Apart:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64).




End Prefix.
End Qz1080.

Module Qz1081.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz630 Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Definition builder_index_body(storage:bool):=function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End Qz1081.

Module Qz1082.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97 Qz8eb.
Import Qz1055 Qzeed Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Definition builder_read_layout {F}(s:state 64 F)bs bo out tab:=
exists hp r,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\
truncate_row s hp r /\retained_read_row s hp bo out bs r /\w2n bo+72<=w2n hp /\w2n out+48<=w2n hp.


Definition builder_change_names:=map strlit["get_code";"add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"].
End Qz1082.

Module Qz1083.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17b Qz17a Qz378 Qz318 Qz61c Qz627 Qze1 Qz629 Qz6fe Qz64e Qzaa7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz649 Qz31f Qz873 Qz874 Qz31e Qz1.
Local Abbreviation getcode := (function_body guestFn_get_code).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition foreign_code_set (p:prog 64) :=
match p with Call _ f args | DecCall _ _ f args _ =>
named_setter f && negb(matches_table transaction_code args)
| _ => false end.
Definition code_lookup_family := Eval vm_compute in grow_preparation 14 [strlit "get_code"].
Definition code_lookup_member f := existsb(fun g=>bool_decide(f=g))code_lookup_family.
Example code_set_sites_checked:
forallb(excluded_entry foreign_code_set code_lookup_member)(functions guestAst)=true /\
excludes_site foreign_code_set code_lookup_member getcode=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1083.

Module Qz1084.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97.
Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Local Abbreviation body:=(function_body guestFn_get_code).





Definition builder_vector_changes := List.tl builder_change_names.
End Qz1084.

Module Qz1085.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Definition code_entry_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code"))
(Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma write_code_entry {F}(s t:state 64 F)ptr codeval len ret:
has_word s(strlit "e")ptr ->has_word s(strlit "code")codeval ->has_word s(strlit "code_len")len ->
w2n ptr+24<=w2n heap_limit ->evaluate(code_entry_fields,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(returning_sequence (Store(increment(strlit "e")(n2w 8))(loc "code")) _ _ _ _ eq_refl E)as(u & Put & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & SetLen & End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(stored_word s u _ (loc "code") _ _ (increment_eval s _ _ (n2w 8) P) C Put)as(_ & _ & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Pu:has_word u(strlit "e")ptr)by(unfold has_word;rewrite Loc;exact P).
assert(Lu:has_word u(strlit "code_len")len)by(unfold has_word;rewrite Loc;exact L).
destruct(stored_word u v _ (loc "code_len") _ _ (increment_eval u _ _ (n2w 16) Pu) Lu SetLen)as(_ & _ & V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;
intros Eq;subst a;unfold outside_bytes in Away;rewrite frame_slot_offset in Away by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
Definition upsert_cell_result {F}(s t:state 64 F) width (frame:heap_assertion) rv:=
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Definition indexed_record_change width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]
(DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem builder_change_record {F} root(start s t:state 64 F) frame width listarg tail ret:
code start=guest_table ->reached root start(indexed_record_change width listarg tail)s ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w width) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v width frame rv) ->
(forall (writer fin:state 64 F) ptr,has_word writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n heap_limit ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_record_change width listarg tail,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & A & Look & Enter & Get & Post & Tail & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2 & body2 & ls2 & rt2 & slot & z & fin & Args & Look2 & Enter2 & Push & Post2 & Write & End & _).
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in *;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look2;rewrite(path_code _ _ C _ _ Post),Decl in Look2;destruct(_ && _)%bool eqn:Shape in Look2;[injection Look2 as <- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr & -> & Fit & Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away & Prior).
pose proof(WriteRow writer fin ptr (bind_same _ _ _) Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem builder_change_code {F} root(start s t:state 64 F) frame codeval len ret:
code start=guest_table ->reached root start(function_body guestFn_add_code_change)s ->
has_word s(strlit "code")codeval ->has_word s(strlit "code_len")len ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 24) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 24 frame rv) ->
evaluate(function_body guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(builder_change_record root start s t frame 24 _ code_entry_fields ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(write_code_entry writer fin ptr codeval len ret Slot);try assumption;
unfold has_word;rewrite Bind by discriminate;assumption.
Qed.
End Qz1085.

Module Qz1086.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import list.
Import Qz1085 Qz4b7 Qzdd1.
Definition balance_entry_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma store_u256_entry {F}(s t:state 64 F)ptr key payload ret:
has_word s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->
w2n ptr+40<=w2n heap_limit ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as <-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
destruct(bounded_store_effect _ (Var Local key) s u None _ 32 (increment_eval s _ _ (n2w 8) P) ltac:(rewrite Off;pose proof(w2n_lt heap_limit);lia) Width Put)as(_ & Writes).
apply Writes;unfold outside_interval,outside_bytes in *;rewrite Off;lia.
Qed.
Theorem builder_change_balance {F} root(start s t:state 64 F) frame payload ret:
code start=guest_table ->reached root start(function_body guestFn_add_balance_change)s ->
FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 40 frame rv) ->
evaluate(function_body guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(builder_change_record root start s t frame 40 _ balance_entry_fields ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(store_u256_entry writer fin ptr (strlit "post_balance") payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End Qz1086.

Module Qz1087.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz1045.
Definition nonce_index:=Panop Mul[loc "i";Const(n2w 16)].
Definition nonce_field:=Op Add[loc "p";nonce_index;Const(n2w 8)].
Definition nonce_raise:=Cmp Lower(panLang.Load One nonce_field)(loc "new_nonce").
Definition nonce_put:=If nonce_raise(Store nonce_field(loc "new_nonce")) Skip.
Definition nonce_match:=Seq nonce_put(panLang.Return(Const(n2w 0))).
Definition nonce_matches:=Cmp Equal(panLang.Load One(Op Add[loc "p";nonce_index]))(loc "idx").
Definition nonce_step:=Seq(If nonce_matches nonce_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma nonce_match_exit {F}(s t:state 64 F)r:evaluate(nonce_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold nonce_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(nonce_put,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound nonce_put eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma nonce_match_frame {F}(s t:state 64 F)data i n val ret:
has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "new_nonce")val ->
i<n ->w2n data+n*16<=dimword 64 ->evaluate(nonce_match,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(returning_sequence nonce_put _ s t ret eq_refl Run)as(u & Put & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold nonce_put in Put;rewrite evaluate_eqn in Put;cbn [evaluate_body]in Put.
destruct(eval s nonce_raise)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as <-].
assert(Addr:eval s nonce_field=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold nonce_field,nonce_index;cbn [eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(stored_word s u _ (loc "new_nonce") _ _ Addr V Put)as(_ & _ & Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite frame_slot_offset in Away by nia;lia.
Qed.
Lemma nonce_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(nonce_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s nonce_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(nonce_match,s))as[[res|]u]eqn:R in E;[|contradiction(nonce_match_exit _ _ _ R)].
injection E as <- <-;pose proof(nonce_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem nonce_loop_frame {F}(data:word 64)n val a:
w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->
forall i(s t:state 64 F)r,i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "new_nonce")val ->
evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Fit Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le P Id Nn V E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(nonce_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(nonce_match_frame (dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qz54.
Lemma nonce_miss_frame {F} i(s t:state 64 F):
has_word s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->state_frame t=state_frame s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Id E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as <-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(nonce_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl);rewrite Case in IH,E;apply IH;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End Qz1087.

Module Qz1088.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import list.
Import Qz1085 Qz4b7 Qzdd1.
Import Qz1086.
Import Qz150.
Definition nonce_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)]
(Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma nonce_append_frame {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
builder_list_layout s l data hp count cap 16 frame ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(pushed_builder_slot entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr & -> & Fit & Keeps).
destruct(returning_sequence (Store(loc "e")(loc "idx")) _ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(apply bind_same).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:has_word writer(strlit "new_nonce")val)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
assert(Su:has_word u(strlit "e")ptr)by(unfold has_word;rewrite LU;exact S).
assert(Vu:has_word u(strlit "new_nonce")val)by(unfold has_word;rewrite LU;exact Nv).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(stored_word u v _ (loc "new_nonce") _ _ (increment_eval u _ _ (n2w 8) Su) Vu PutN)as(_ & _ & CellsN).
destruct(Keeps a O)as(Away & Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];
intro Eq;subst a;unfold outside_bytes in Away;try rewrite frame_slot_offset in Away by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
End Qz1088.

Module Qz1089.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import list.
Import Qz1085 Qz4b7 Qzdd1.
Import Qz1086.
Import Qz150.
Import Qz1087 Qz1088 Qz2ac Qz488 Qz8c Qzd4 Qz1c4 Qz1c5 Qz362 Qz42 Qz54.
Definition nonce_count_entry:=Dec(strlit "n")One(header_load(strlit "l")8)
(Dec(strlit "p")One(header_load(strlit "l")0)
(Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)nonce_append))).
Definition nonce_scan_layout {F}(s:state 64 F)l hp frame:=exists data n cap,builder_list_layout s l data hp n cap 16 frame.
Ltac nonce_bind := unfold has_word in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem builder_change_nonce {F} root(start s t:state 64 F)frame idx val ret:
mapped start ->reached root start(function_body guestFn_add_nonce_change)s ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
(forall u v rv,reached root start(function_body guestFn_bal_ensure_account)u ->evaluate(function_body guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) ->
(forall u l,reached root start nonce_count_entry u ->has_word u(strlit "l")l ->exists hp,heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\nonce_scan_layout u l hp frame) ->
evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ad & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ At) Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Post Tail)as(x & u & Read & Here & After & Mem).
destruct(scalar_load_word _ _ _ Read)as(l & ->).

destruct(Layout _ l Here (bind_same _ _ _))as(hp & H & High & data & n & cap & Lay).
pose proof Lay as ((D & Nn & K) & Size & Pos & Width & Span & Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here After)as(count & u2 & ReadN & Here2 & Tail2 & Mem2).
pose proof(returning_list_field _ l 8 (n2w n) count (bind_same _ _ _) Nn ReadN)as ->.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base & u3 & ReadP & Here3 & Tail3 & Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in * end.
pose proof(returning_list_field count_st l 0 data base ltac:(unfold count_st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) D ReadP)as ->.
destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i & fin & ReadI & Here4 & Final & Mem4);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:has_word scan(strlit "p")data)by(unfold scan,count_st;nonce_bind).
assert(Is:has_word scan(strlit "i")(n2w 0))by(apply bind_same).
assert(Ns:has_word scan(strlit "n")(n2w n))by(unfold scan,count_st;nonce_bind).
assert(Vs:has_word scan(strlit "new_nonce")val)by(unfold scan,count_st;nonce_bind).
assert(Xs:has_word scan(strlit "idx")idx)by(unfold scan,count_st;nonce_bind).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(nonce_loop_frame data n val a Fit ltac:(destruct(Apart a O)as(_ & Away & _);unfold outside_bytes in *;lia) 0 scan fin _ ltac:(lia) Ps Is Ns Vs R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q Is R)as Same.
assert(Lq:has_word q(strlit "l")l).
{ unfold has_word;rewrite(framed_sound (strlit "l") (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);unfold scan,count_st;nonce_bind. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M (reached_child _ _ _ _ _ _ Here4 (seq_right_run _ _ _ _ R))).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp n cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite <-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(nonce_append_frame q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End Qz1089.

Module Qz108a.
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
Import Qz31f Qz318 Qz5 Qz81 Qz628 Qz3 Qze1 Qz1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition balance_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (DecCall _ _ second [_;Const width;_] _)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
Definition calls_balance_change(f:funname):=bool_decide(f=strlit "add_balance_change").
Example balance_change_entry_checked:
forallb(declaration_origin balance_change_entry calls_balance_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent balance_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_balance_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_balance_change)en ->
exists val,FLOOKUP(locals en)(strlit "post_balance")=Some val /\shape_of val=Comb[One;One;One;One].
Proof.
intros C At;destruct balance_change_entry_checked as(Decl & Parents).
destruct(reached_incoming balance_change_entry (fun _=>false) calls_balance_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_balance_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(function_body guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
eexists;split;[reflexivity|symmetry;assumption].
Qed.
End Qz108a.

Module Qz108b.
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
Import Qz31f Qz318 Qz5 Qz81 Qz628 Qz3 Qze1 Qz1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition nonce_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ second [_;Const width] _))))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_push") &&(w2n width=?16)
|_=>false end.
Definition calls_nonce_change(f:funname):=bool_decide(f=strlit "add_nonce_change").
Example nonce_change_entry_checked:
forallb(declaration_origin nonce_change_entry calls_nonce_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent nonce_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_nonce_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_nonce_change)en ->
exists idx val,has_word en(strlit "idx")idx /\ has_word en(strlit "new_nonce")val.
Proof.
intros C At;destruct nonce_change_entry_checked as(Decl & Parents).
destruct(reached_incoming nonce_change_entry (fun _=>false) calls_nonce_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_nonce_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(function_body guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qz108b.

Module Qz108c.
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
Import Qz31f Qz318 Qz5 Qz81 Qz628 Qz3 Qz1 Qze1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition code_change_entry(p:prog 64):=match p with
|DecCall _ _ first _ (DecCall _ _ second [_;Const width;_] _)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?24)
|_=>false end.
Definition calls_code_change(f:funname):=bool_decide(f=strlit "add_code_change").
Example code_change_entry_checked:
forallb(declaration_origin code_change_entry calls_code_change)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent code_change_entry(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_code_change_values {F}(s en:state 64 F):
code s=guest_table ->reached builder_incorporation_call s (function_body guestFn_add_code_change)en ->
exists c n,has_word en(strlit "code")c /\has_word en(strlit "code_len")n.
Proof.
intros C At;destruct code_change_entry_checked as(Decl & Parents).
destruct(reached_incoming code_change_entry (fun _=>false) calls_code_change Decl Parents builder_incorporation_call s en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & Edge & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate|].
unfold calls_code_change in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in *;repeat match goal with H:One=shape_of ?v |- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qz108c.

Module Qz108d.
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
Import Qz31f Qz318 Qz5 Qz81 Qz628 Qz3 Qze1 Qz1.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition storage_write_entry(p:prog 64):=match p with
|DecCall _ _ first _ (Dec _ _ _ (DecCall _ _ second _ (Dec _ _ _ (Seq _ (DecCall _ _ third [_;Const width;_] _)))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "htab_get") &&bool_decide(third=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
End Qz108d.

Module Qz108e.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import list.
Import Qz1085 Qz4b7 Qzdd1.
Import Qz1086 Qz150.
Definition storage_value_fields:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "new_value"))(panLang.Return(Const(n2w 0))).
Definition storage_upsert:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]storage_value_fields.
End Qz108e.

Module Qz108f.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz679 Qze3 Qz159 Qz50 Qz67.
Import Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import list.
Import Qz1085 Qz4b7 Qzdd1.
Import Qz1086.
Import Qz108e Qz629 Qz679 Qz471 Qz488 Qz627 Qz17b.
Section Storage.
Context {F:Type}(root:prog 64)(start:state 64 F)(frame:heap_assertion)(payload:panSem.v 64).
Hypothesis Code:code start=guest_table.
Hypothesis Shape:shape_of payload=Comb[One;One;One;One].
Definition storage_prefix_function f:=List.In f [strlit "bal_ensure_account";strlit "htab_get";strlit "lst_new";strlit "htab_set"].
Hypothesis Writers:forall f (vs:list(panSem.v 64)) b ls rt en u val,storage_prefix_function f ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->forall a,cells frame a ->memory u a=memory en a.
Hypothesis Push:forall u v rv l idx,reached root start(function_body guestFn_lst_upsert_idx)u ->has_word u(strlit "l")l ->has_word u(strlit "idx")idx ->has_word u(strlit "esz")(n2w 40) ->
evaluate(function_body guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->upsert_cell_result u v 40 frame rv.
Definition storage_returns p:=forall(s t:state 64 F)ret,reached root start p s ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.




Definition storage_normal p:=forall(s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
forall a,cells frame a ->memory t a=memory s a.
Lemma storage_call dst f args:storage_prefix_function f ->storage_normal(Call(Some(local_destination dst,None))f args).
Proof.
intros Member s t At Run a O;destruct(returning_local_call s t dst f args Run)as(b & ls & rt & val & u & Entry & E & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & Args & Look & Tick);rewrite(path_code _ _ Code _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Writers _ _ _ _ _ _ _ _ Member Look Enter E a O)).
Qed.
Lemma storage_seq p q:storage_normal p ->storage_normal q ->storage_normal(Seq p q).
Proof.
intros P Q s t At Run a O;destruct(seq_done _ _ _ _ Run)as(u & L & R).
rewrite(Q u t (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ L)) R a O).
exact(P s u (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) L a O).
Qed.


Lemma storage_before p q:falls_through p=true ->framed(strlit "new_value")p=true ->storage_normal p ->storage_returns q ->storage_returns(Seq p q).
Proof.
intros Fall Fr P Q s t ret At V Run a O;destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & One & Two).
rewrite(Q u t ret (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ One)) (eq_trans(framed_sound _ _ Fr _ _ _ One Logic.I)V) Two a O).
exact(P s u (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) One a O).
Qed.


End Storage.
End Qz108f.

Module Qz1090.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17b Qz17a Qz378 Qz318 Qz61c Qz627 Qze1 Qz629 Qz6fe Qz64e Qzaa7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz103e Qz1 Qzd4 Qz527 Qzdaf Qzd87 Qz14b Qz54.
Definition removal_calls:=listed_builder_call (map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition removal_helper p:=p=function_body guestFn_bal_remove_change \/p=function_body guestFn_remove_storage_write.
Lemma removal_helpers_checked p:removal_helper p ->cell_body(fun _ _=>false)removal_calls p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition removal_list_layout {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,
has_word s(strlit "l")l /\has_word s(strlit "esz")(n2w width) /\gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word(n2w n) /\
0<width /\width+32<dimword 64 /\w2n data+n*width<=dimword 64 /\
forall a,cells frame a ->a<>(l+n2w 8)%w /\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition removal_table_layout {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,
has_word en(strlit "t")tab /\indexed_rollback_table en tab nodes order root bytes current cap live tag /\0<w2n current /\
disjoint_cells(cells frame)(journal_cell tab nodes order cap).
Theorem builder_removal_frames {F} root(s t:state 64 F) frame ret:
removal_helper root ->code s=guest_table ->
(forall u,reached root s(function_body guestFn_bal_list_remove_idx)u ->removal_list_layout u frame) ->
(forall u v,reached root s(function_body guestFn_htab_del)u ->
evaluate(function_body guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->removal_table_layout u frame) ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(checked_normal_effect_body root s a C (fun _=>false)(fun _ _=>false) removal_calls _
ltac:(intros;discriminate) ltac:(intros;discriminate) _ (removal_helpers_checked root Helper) _ _ _ (reached_root _ _) Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g & Member & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g [strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_get).
exact(read_table_keeps_cell (function_body guestFn_htab_get) u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects) E).
- lookup_merge_table_body Lookup (function_body guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l & data & n & width & L & W & D & Nn & Pos & Small & Fit & Apart).
destruct(Apart a Owned)as(H & A);exact(builder_remove_list_frame u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup (function_body guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+ destruct(Deletes u v At E)as(tab & ns & ord & root' & bytes & current & cap & live & tag & T & Index & Pos & Sep).
change(holds(word_points_to a(memory u a))(memory v)).
apply(indexed_guest_delete_frame u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x -> Hit;exact(Sep a Owned Hit).
+ pose proof(unsuccessful_deletion_preserves_frame u v rv Cu E Miss)as Same;rewrite(f_equal (@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End Qz1090.

Module Qz1091.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzd66.
Import Qze99 Qze97.
Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Import Qz1084 Qz5be Qz7c1 Qz2db.
Import Qz1085 Qz1086 Qz1089 Qz108a Qz108b Qz108c Qz108d Qz108f Qz1090 Qzfe7 Qz378.
Local Abbreviation root:=builder_incorporation_call.





Definition builder_retained_snapshot (bs:word 64)(r:table_instance) (old:word_heap):heap_assertion.
Proof.
set(read:=fun a=>exists base n,retained_read_regions bs r base n /\contained_word base n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qz1091.

Module Qz1092.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.

Import Qz81 Qzb7.
Import finite_map.
Definition table_guard i upper:exp 64:=Cmp Less (Var Local i) (Var Local upper).




Section Scan.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable i upper:panLang.varname.
Variable body:prog 64.
Let g:=table_guard i upper.
Let loop:=While g body.
Variable price:N.
Variable ready:state 64 F->Prop.
Hypothesis tick_ready:forall st,ready st -> ready(dec_clock st).
Hypothesis repeat_ready:forall st u,mapped st -> ready st -> evaluate(body,dec_clock st)=(None,u) -> ready u.
Hypothesis advance:nested_stride i body=Some 1.
Hypothesis preserve:nested_stride upper body=Some 0.


End Scan.
End Qz1092.

Module Qz1093.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz29f Qz2a1 Qz1092 Qz29b Qz2a0 Qz29e Qzb7 Qz26 Qze0 Qz1 Qze7 Qz189 Qz184 Qz50 Qz4d Qzd4.
Fixpoint declarations_for key (p:prog 64) : list (prog 64) :=
match p with Dec k _ _ b=>if decide(k=key) then p::declarations_for key b else declarations_for key b
| DecCall _ _ _ _ b|While _ b|Call (Some(_,Some(_,(_,b)))) _ _=>declarations_for key b
| Seq a b|If _ a b=>declarations_for key a++declarations_for key b
| _=>[] end.
Definition builder_storage_scan:=List.hd Skip (declarations_for (strlit "icap") (function_body guestFn_update_builder_from_tx)).
Definition storage_scan_body:=match builder_storage_scan with Dec _ _ _ (Dec _ _ _ (While _ b))=>b|_=>Skip end.
Definition storage_scan_guard:=table_guard (strlit "j") (strlit "icap").
Definition storage_scan_loop:=While storage_scan_guard storage_scan_body.
Example storage_scan_shape:builder_storage_scan=
Dec (strlit "icap") One (panLang.Load One (increment (strlit "inner") (n2w 24)))
(Dec (strlit "j") One (panLang.Const(n2w 0)) storage_scan_loop).
Proof. reflexivity. Qed.
Definition storage_row_quote:=counted_quote builder_calls 0 storage_scan_body.
Import Qz299 Qz81.


Local Opaque guest_table normal_lookup builder_table incorporation_effects storage_scan_body.




Definition storage_scan_cost n count:=
statement_steps builder_storage_scan+2+(statement_steps storage_scan_loop+(statement_steps storage_scan_loop+n)*count).


Definition bounded_count_at {F} (s:state 64 F) key limit :=
exists tab pos,has_word s key tab /\ leaf_table_slot s tab 24 pos /\ w2n pos<=limit.
End Qz1093.

Module Qz1094.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz29f Qz2a1 Qz1092 Qz29b Qz2a0 Qz29e Qzb7 Qz26 Qze0 Qz1 Qze7 Qz189 Qz184 Qz50 Qz4d.
Import Qz1093 Qz219 Qz81 Qz299.
Definition inner_storage_row:=39574808182400116173612634423837770635795690903279918597762178438791.
Definition inner_storage_work := storage_scan_cost inner_storage_row (layout_capacity 32).
Definition inner_region (p:prog 64) := match p with
| Dec key _ _ _=>if decide(key=strlit "icap") then Some inner_storage_work else None
| _=>None end.
Definition account_scan_region:=List.hd Skip (declarations_for (strlit "cap") (function_body guestFn_update_builder_from_tx)).
Definition account_scan_body:=match account_scan_region with Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition storage_outer_tail:=match account_scan_region with Dec _ _ _ (Dec _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition prep_storage_scan:=match storage_outer_tail with Dec _ _ _ p=>p|_=>Skip end.
Definition storage_outer_body:=match prep_storage_scan with Seq _ (Seq _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition outer_guard:=table_guard (strlit "i") (strlit "cap").
Definition layout_row_quote:=region_quote inner_region (fun _ _=>None) builder_calls.




Definition table_layout_at {F} (s:state 64 F) key size stride :=
exists tab keys nodes order pos cap,has_word s key tab /\ insertion_table_layout s tab keys nodes order pos size stride cap.
Definition layout_at_site {F} root (start:state 64 F) p key size stride :=
forall st,reached root start p st -> mapped st -> guest_arenas st -> table_layout_at st key size stride.
Record builder_tables {F} root (start:state 64 F) : Prop := {
account_rows_layout:layout_at_site root start account_scan_region (strlit "aw") 20 24;
outer_rows_layout:layout_at_site root start prep_storage_scan (strlit "outer") 20 24;
inner_rows_layout:layout_at_site root start builder_storage_scan (strlit "inner") 32 32 }.

Definition count_at_site {F} root (start:state 64 F) p key limit :=
forall st,reached root start p st -> mapped st -> guest_arenas st -> bounded_count_at st key limit.
Record builder_counts {F} root (start:state 64 F) : Prop := {
account_count_bound:count_at_site root start account_scan_region (strlit "aw") (layout_capacity 24);
outer_count_bound:count_at_site root start prep_storage_scan (strlit "outer") (layout_capacity 24);
inner_count_bound:count_at_site root start builder_storage_scan (strlit "inner") (layout_capacity 32) }.









Local Opaque account_scan_body storage_outer_body region_quote inner_region inner_storage_work.







Definition account_row_work:=4971464577897956904444706464591755261817862782776706785066877.
Definition outer_row_work:=138323887874342188455935734082553391652535524425380038758746851950376662625.
End Qz1094.

Module Qz1095.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz29f Qz2a1 Qz1092 Qz29b Qz2a0 Qz29e Qzb7 Qz26 Qze0 Qz1 Qze7 Qz189 Qz184 Qz50 Qz4d.
Import Qz1093 Qz219 Qz81 Qz299.
Import Qz1094 Qz7da.
Definition outer_scan_cost row limit b :=statement_steps (While outer_guard b)+(statement_steps (While outer_guard b)+row)*limit.


Definition builder_exit:prog 64:=panLang.Return (panLang.Const(n2w 0)).
Definition table_length_arg key:exp 64:=panLang.Load One (increment key (n2w 24)).
Definition set_outer_count:prog 64:=Assign Local (strlit "cap") (table_length_arg (strlit "outer")).
Definition reset_outer_index:prog 64:=Assign Local (strlit "i") (panLang.Const(n2w 0)).
Definition outer_scan_end:=Seq (While outer_guard storage_outer_body) builder_exit.
Example prep_shape:prep_storage_scan=Seq set_outer_count (Seq reset_outer_index outer_scan_end).
Proof. reflexivity. Qed.
Definition storage_prep_work:=1+(statement_steps set_outer_count+
(1+(statement_steps reset_outer_index+(1+(outer_scan_cost outer_row_work (layout_capacity 24) storage_outer_body+statement_steps builder_exit))))).
Local Opaque guest_table incorporation_effects storage_outer_body account_scan_body.
Local Opaque storage_row_quote layout_row_quote inner_storage_row outer_row_work account_row_work.
End Qz1095.

Module Qz1096.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz29f Qz2a1 Qz1092 Qz29b Qz2a0 Qz29e Qzb7 Qz26 Qze0 Qz1 Qze7 Qz189 Qz184 Qz50 Qz4d.
Import Qz1093 Qz219 Qz81 Qz299.
Import Qz1094 Qz7da.
Import Qz1095 Qz2a2.
Definition outer_table_arg:exp 64:=panLang.Load One (Op asm.Add [Var Global(strlit "ts");panLang.Const(n2w 32)]).
Example storage_tail_shape: storage_outer_tail=Dec (strlit "outer") One outer_table_arg prep_storage_scan.
Proof. reflexivity. Qed.
Definition storage_tail_cost:=statement_steps storage_outer_tail+storage_prep_work.


Definition after_account_count := Dec (strlit "i") One (panLang.Const(n2w 0)) (Seq (While outer_guard account_scan_body) storage_outer_tail).
Example account_scan_shape:account_scan_region=Dec (strlit "cap") One (table_length_arg (strlit "aw")) after_account_count.
Proof. reflexivity. Qed.


Local Opaque layout_row_quote account_scan_body account_row_work region_quote storage_tail_cost.


Definition account_table_arg:exp 64:=panLang.Load One (Op asm.Add [Var Global(strlit "ts");panLang.Const(n2w 16)]).
Definition builder_after_index:=Dec (strlit "aw") One account_table_arg account_scan_region.
Definition builder_program:=function_body guestFn_update_builder_from_tx.
Example builder_entry_shape:builder_program=Dec (strlit "idx") One (Var Global(strlit "bal_index")) builder_after_index.
Proof. reflexivity. Qed.
End Qz1096.

Module Qz1097.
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
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1033 Qz1038 Qz6a5 Qz8c5 Qzd6e Qz670 Qz4a Qz1c6 Qz8f Qz17c.
Import Qz1094 Qz1095 Qz1096 Qz4d Qze0 Qz41 Qz1093 Qz6fe Qz651.
Import Qz54.
Lemma empty_builder_storage_frame {F}(s t:state 64 F)tx tab rv:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 32 tab ->
gas_cell s tab 24=Word(n2w 0) ->evaluate(storage_outer_tail,s)=(Some(panSem.Return rv),t) ->
state_frame t=state_frame s.
Proof.
intros Ts Slot Count Run;rewrite storage_tail_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Prep & ->).
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(field_load_value s "ts" tx 32 tab Ts Slot)in Read;injection Read as <-.
rewrite prep_shape in Prep.
destruct(returning_sequence set_outer_count _ _ _ _ eq_refl Prep)as(mid & AssignCap & Tail).
rewrite evaluate_eqn in AssignCap;cbn [set_outer_count evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:has_word st(strlit "outer")tab)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold table_length_arg in LoadedValue;cbn[eval]in LoadedValue;rewrite(increment_eval _ _ _ (n2w 24) O)in LoadedValue.
change(mem_load One (tab+n2w 24)%w (memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold gas_cell in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as <-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
destruct(returning_sequence reset_outer_index _ _ _ _ eq_refl Tail)as(last & Reset & Finish).
rewrite evaluate_eqn in Reset;cbn[reset_outer_index evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as <-|discriminate Reset].
unfold outer_scan_end in Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
rewrite(evaluate_eqn(While _ _))in Finish;cbn[evaluate_body outer_guard Qz1092.table_guard eval set_var set_locals locals]in Finish;rewrite !FLOOKUP_UPDATE in Finish;cbn[negb]in Finish.
rewrite evaluate_eqn in Finish;injection Finish as _ <-;reflexivity.
Qed.
End Qz1097.

Module Qz1098.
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
Lemma withdraw_record_read {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ s t rv eq_refl Run)as(u & SetIt & End).
apply(tables_at_frame u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(withdraw_write_return s u bo arr idx w BlockRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_tables {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->withdrawal_tables last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(withdraw_write_return s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(tables_at_frame u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(withdraw_write_return m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm (tables_at_frame u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(tables_at_frame z t _ _ _ _(eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(withdraw_record_read en f bo arr idx w addr r Me (tables_at_frame z en _ _ _ _ Entry Zt) Lo Hi Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(tables_at_frame last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit(tables_at_frame f before _ _ _ _ Exit Ft)End Time)).
Qed.
End Qz1098.

Module Qz1099.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzd13 Qzd51 Qzd22 Qz1c3.
Theorem output_nibble_order input ctxt s0 k out p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out p u ->allocated_before_block u nibble_key 64.
Proof.
intros D start At Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Reach)as(bs & ptr & B & P & Fit).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(path_code _ _ C _ _ Reach)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qz1099.

Module Qz109a.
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
Theorem output_withdrawal_optional input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account_optional)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(withdraw_optional_tables s t bo arr idx w addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Visit)as(bs & nib & B & Nib & Above).
pose proof W as(hp & a & d & e & H & Al & Top & Sk & J & Cap & Bs & _);rewrite Bs in B;injection B as <-.
exact(withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower v D (reached_trans _ _ _ _ _ _ Out Visit)W Order Nib Above U P End ltac:(lia)).
Qed.
End Qz109a.

Module Qz109b.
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
Definition empty_account_family (f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qz17c.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family empty_sender_call)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_empty_account {F}(start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->evaluate(empty_sender_call,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M Base Site St Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(tables_across_journal_frame s t bo arr idx w hp next St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz109b.

Module Qz109c.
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
Import Parameters.
Import Qz95a Qz95b Qz95e Qz4f Qz159 Qz40 Qz1c.
Import Qzd47 Qzaf0 Qz1c6 Qz4a Qzce2 Qzc02 Qzcd7 Qz1.
Import Qz173 Qzd48 Qz184 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzc01 Qzcd0 Qzcd1 Qz1e Qz81 Qze1 Qz8f Qz890 Qz2ac Qzd4e.
Import Qzd4f Qzd50 Qzd1f Qzc05.
Lemma request_output_same {F}(s t:state 64 F) bo arr idx:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros W G D B (hp & buf & bs & tab & H & Sk & Lo & Gap & Fields & Rows).
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Lo|split;[exact Gap|split]]]].
- exact(output_fields_same s t bo _ _ G W D Fields).
- apply(block_middle_frame s t hp bs tab _ Rows);try assumption;intros;now rewrite ?G,?W.
Qed.


Lemma request_output_append {F}(s t:state 64 F)bo arr idx rv:
mapped s ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
request_output_state t bo arr (idx+n2w 1)%w.
Proof.
intros M (hp & buf & bs & tab & H & Sk & Lo & Gap & (B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows) Count Run.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx (or_intror(or_introl eq_refl)))as(_ & I).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(returning_append_owned s t hp bo arr idx bs tab (request_output_regions buf bo arr) len rv M H Hi Len B A I ltac:(lia) Fit Count
(or_intror(or_introl(conj eq_refl eq_refl))) (or_intror(or_intror(conj eq_refl eq_refl))) Rows Run)as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,buf,bs,tab;split;[exact Hp|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Lo|split;[exact Gap|split;[|exact Kept]]]]].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v [E|[E|[]]];inversion E;subst;split;first [lia|assumption].
Qed.
End Qz109c.

Module Qz109d.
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
Import Qz1c6 Qz3 Qz1 Qz150 Qz16a Qz156 Qz18 Qz67 Qz5 Qz86 Qz159 Qz4f.
Import Qz9d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation cpbody:=(function_body guestFn_acct_copy).
Lemma acct_copy_range {F}(s t:state 64 F)hp rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=heap_next hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n heap_limit /\globals t=globals s |+(strlit "heap_ptr",ValWord next) /\ unchanged_around_bytes s t (w2n hp) 56.
Proof.
intros M H Hi Run next;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z(n2w 56) val(proj1 M)eq_refl Alloc)as(base & Ptr & Grow & Top & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in *.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(returning_sequence copy (panLang.Return(Var Local(strlit "b"))) b last rv eq_refl Tail)as(u & Write & Ret).
assert(Cb:code b=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:has_word b(strlit "b")hp)by(unfold b;apply bind_same).
destruct(Qz156.copy_call_range b u (Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56)) hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity) ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia) Write)as(Lu & Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ copy_globals_env copy eq_refl b u _ Cb Write)).
assert(Ku:has_word u(strlit "b")hp)by(unfold has_word;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold has_word in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as <- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s |+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End Qz109d.

Module Qz109e.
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
Import Qz1c6 Qz3 Qz1 Qz150 Qz16a Qz156 Qz18 Qz67 Qz5 Qz86 Qz159 Qz4f.
Import Qz9d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz109d.
Definition fresh_allocation_frame {F}(s t:state 64 F)(floor next:word 64):=
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(function_body guestFn_acct_copy).
Lemma acct_copy_fresh {F}(s t:state 64 F)hp rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->
let next:=heap_next hp(n2w 56)in rv=ValWord hp /\w2n hp+56<=w2n next<=w2n heap_limit /\fresh_allocation_frame s t hp next.
Proof.
intros M H Hi Run next;destruct(acct_copy_range s t hp rv M H Hi Run)as(R & B & G & Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End Qz109e.

Module Qz109f.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd Qz9d Qzc Qz10 Qz84 Qzcb Qz147 Qz152 Qz14a Qz153 Qz8c Qzd4.
Import Qz156 Qz679 Qze0 Qz1c6 Qz18 Qz55 Qz17c.
Definition deposit_offset k (off:N):exp 64:=if off=?0 then Var Local(strlit k) else Op Add[Var Local(strlit k);Const(n2w off)].
Definition deposit_chunks:list(N*N*N):=[(0,192,48);(48,288,32);(80,352,8);(88,416,96);(184,544,8)].
Definition copy_deposit_chunk (chunk:N*N*N):prog 64:=let '(dst,src,len):=chunk in
copy_call (deposit_offset "out" dst)(deposit_offset "data" src)(Const(n2w len)).
Definition deposit_copies chunks:prog 64:=List.fold_right (fun c q=>Seq(copy_deposit_chunk c)q)(panLang.Return(Const(n2w 0)))chunks.
Lemma eval_deposit_offset {F}(s:state 64 F)k off base:
has_word s(strlit k)base ->eval s(deposit_offset k off)=Some(ValWord(base+n2w off)%w).
Proof.
intros V;unfold deposit_offset;destruct(off=?0)eqn:E.
- apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact V.
- cbn[eval extra.OPT_MMAP];unfold has_word in V;rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem deposit_copies_frame {F} chunks (s t:state 64 F)out rv:
Forall(fun c:N*N*N=>fst(fst c)<192 /\fst(fst c)+snd c<=192)chunks ->
code s=guest_table ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(deposit_copies chunks,s)=(Some(panSem.Return rv),t) ->unchanged_around_bytes s t (w2n out)192.
Proof.
intros Valid;revert s;induction Valid as[|[[dst src] len] more Fits All IH];intros s C Out Room Run.
- change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _ <-;unfold unchanged_around_bytes;intros;reflexivity.
- cbn[fst snd]in Fits.
destruct(returning_sequence (copy_deposit_chunk(dst,src,len))(deposit_copies more) s t rv eq_refl Run)as(u & Copy & Tail).
assert(Off:w2n(out+n2w dst)%w=w2n out+dst).
{ apply frame_slot_offset;lia. }
destruct(Qz156.copy_call_range s u (deposit_offset "out" dst)(deposit_offset "data" src)(Const(n2w len)) _ len C (eval_deposit_offset s "out" dst out Out) eq_refl
ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite Off;lia) Copy)as(L & Write).
pose proof(IH u (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) ltac:(unfold has_word;rewrite L;exact Out) Room Tail)as Rest.
intros a Away;rewrite Rest by exact Away;apply Write;rewrite Off;destruct Away;[left|right];lia.
Qed.
End Qz109f.

Module Qz10a0.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfd Qz9d Qzc Qz10 Qz84 Qzcb Qz147 Qz152 Qz14a Qz153 Qzd4.
Import Qz109f Qz16a Qz86 Qz4f5 Qz55 Qz42 Qz8c Qzdc9 Qz81 Qze1 Qz906 Qz67 Qz150 Qz159 Qz4f Qz1c6 Qz54.
Definition deposit_effect {F}(s t:state 64 F)(out:word 64):=globals t=globals s /\unchanged_around_bytes s t(w2n out)192.
Definition deposit_phase (p:prog 64):=forall F(s t:state 64 F)hp out rv,code s=guest_table ->heap_ptr_at s hp ->
has_word s(strlit "mark")hp ->has_word s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Lemma deposit_effect_transport {F}(s t u z:state 64 F)out:
memory_globals u=memory_globals s ->memory_globals t=memory_globals z ->deposit_effect u z out ->deposit_effect s t out.
Proof. intros A B(G & W);injection A as Mu Gu;injection B as Mt Gt;split;[congruence|intros a L;rewrite Mt,<-Mu;exact(W a L)]. Qed.
Lemma deposit_phase_seq p q:arithmetic_read_only(arithmetic_reader 8)p=true ->
framed(strlit "mark")p=true ->framed(strlit "out")p=true ->deposit_phase q ->deposit_phase(Seq p q).
Proof.
intros Read Mark Output Tail F s t hp out rv C H K O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:Left;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8)p Read s u _ C Left)as Data.
- injection Run as -> <-;injection Data as Mu Gu;split;[exact Gu|intros a _;rewrite Mu;reflexivity].
- apply(deposit_effect_transport s t u t out Data eq_refl);apply(Tail F u t hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Left)C)).
+ unfold heap_ptr_at;rewrite(f_equal snd Data:globals u=globals s);exact H.
+ unfold has_word;rewrite(framed_sound _ _ Mark _ _ _ Left Logic.I);exact K.
+ unfold has_word;rewrite(framed_sound _ _ Output _ _ _ Left Logic.I);exact O.
+ exact Room.
+ exact Run.
Qed.
Lemma deposit_phase_dec key sh e q:key<>strlit "mark" ->key<>strlit "out" ->deposit_phase q ->deposit_phase(Dec key sh e q).
Proof.
intros X Y Tail F s t hp out rv C H K O Room Run.
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v & last & At & Body & Close).
apply(deposit_effect_transport s t (set_var key v s) last out eq_refl (f_equal (@memory_globals F) Close)).
apply(Tail F (set_var key v s) last hp out rv C H);try assumption;unfold has_word,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma deposit_phase_bind key sh f args q:key<>strlit "mark" ->key<>strlit "out" ->arithmetic_reader 8 f=true ->
deposit_phase q ->deposit_phase(DecCall key sh f args q).
Proof.
intros X Y Allowed Tail F s t hp out rv C H K O Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Call & Body & ->).
rewrite C in Look;pose proof(arithmetic_reader_sound 8 f Allowed vs pc ls rt Look (set_locals ls(dec_clock s)) z _ C Call)as Data.
set(mid:=set_var key v(set_locals(locals s)z))in *.
assert(M:memory_globals mid=memory_globals s)by exact Data.
apply(deposit_effect_transport s _ mid last out M eq_refl).
apply(Tail F mid last hp out rv (eq_trans(evaluate_code_invariant _ _ _ _ Call)C)).
- unfold heap_ptr_at;rewrite(f_equal snd M:globals mid=globals s);exact H.
- unfold mid,has_word,set_var;cbn[ set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold mid,has_word,set_var;cbn[ set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact Room.
- exact Body.
Qed.
End Qz10a0.

Module Qz10a1.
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
Import Parameters.
Import Qz95b Qz95e Qz4f Qz159 Qz1c.
Import Qzd47 Qzaf0 Qzce2 Qzc02 Qz1.
Import Qz173 Qzd48 Qz184 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzc01 Qzcd0 Qzcd1 Qz1e Qz81 Qze1 Qz8f Qz890 Qz2ac Qzd4e.
Import Qzd4f Qzd50 Qzc05.
Import Qzd67 Qz4a Qzd4 Qzd1f Qzcd7.
Import Qzdd0 Qz95a Qz156 Qz150 Qz40 Qz1c6 Qz86 Qzfd Qz679.

Import Qz10a0.
Import Qz69f Qz42 Qz906 Qz95a Qz40 Qzdd0 Qz150 Qze1 Qze3.
Import Qz54 Qz1e Qz5f3 Qz8f Qz8b8 Qz479 Qz4f5 Qz55 Qz109c Qzd50.
Section ReturningOutput.
Context {F}(start:state 64 F) (lower:N)(bo arr idx:word 64).
Local Abbreviation root:=Qz1e.entry_call.
Local Abbreviation output s:=(request_output_state s bo arr idx).














End ReturningOutput.
End Qz10a1.

Module Qz10a2.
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
Theorem output_withdrawal_account input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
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
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_optional input ctxt s0 k out en z bo arr idx w addr lower v D Out Here (tables_at_frame s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(tables_at_frame mid t _ _ _ _(eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
exact(withdrawal_empty_account start b mid bo arr idx w M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)B Call).
Qed.
End Qz10a2.

Module Qz10a3.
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
Lemma withdraw_empty_destroy {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_tables s bo arr idx w ->
evaluate(function_body guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Run;pose proof(destroy_storage_empty_frame s t ret M(withdrawal_tables_empty _ _ _ _ _ S)Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(withdrawal_tables_same bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_account {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(tables_at_frame fin u _ _ _ _ Exit(withdraw_empty_destroy en fin bo arr idx w v Me(tables_at_frame s en _ _ _ _ Entry S)E))as U.
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
apply(tables_at_frame z t _ _ _ _(direct_return_frame _ _ _ _ End));exact(set_account_call_tables u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_tables {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(withdrawal_tables last bo arr idx w);apply(tables_at_frame z last _ _ _ _(direct_return_frame _ _ _ _ End)).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|exact Up].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
exact(tables_at_frame fin z _ _ _ _ Exit(withdrawal_destroy_account en fin bo arr idx w addr v0 Me(tables_at_frame b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End Qz10a3.

Module Qz10a4.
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
Lemma fresh_account_copy_call {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(account_copy_call,s)=(None,t) ->
has_word t(strlit "a")hp /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\fresh_allocation_frame s t hp(heap_next hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc & ls & rt & rv & z & (vs & A & L & NZ) & Body & Frame & Bind).
assert(Fn:FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(acct_copy_fresh en z hp rv M H Hi Body)as(-> & Bound & G & W)end.
split;[unfold has_word;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(state_frame t)=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma account_update_before_commit {F} root (start b fin:state 64 F) hp rv:
mapped start ->reached root start after_account_lookup b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) /\state_frame fin=state_frame post /\clock fin=clock post /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
memaddrs mid=memaddrs b /\be mid=be b.
Proof.
intros M Next H Hi Rest.
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached root start after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached root start commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End Qz10a4.

Module Qz10a5.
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
Import Qz8c Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz67 Qz4a Qz159 Qz4f Qz40 Qz2ac Qzdd0 Qz679 Qz109e Qzbfc Qz54 Qz4f5 Qzdd1 Qzd50 Qz109c Qz10a1 Qz81 Qze1 Qz1e Qz173.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Import Qz10a4.
Lemma copied_account_call {F}(s t:state 64 F)hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(account_copy_call,s)=(None,t) ->
has_word t(strlit "a")hp /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\deposit_heap_frame s t hp(heap_next hp(n2w 56)).
Proof. exact(fresh_account_copy_call s t hp). Qed.
End Qz10a5.

Module Qz10a6.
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
Theorem output_withdrawal_credit input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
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

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_account input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (tables_at_frame s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(copied_account_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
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
assert(Fm:deposit_heap_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(tables_across_journal_frame b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
exact(tables_at_frame f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(direct_return_frame _ _ _ _ R)Exit)))(withdrawal_commit_tables en f bo arr idx w addr hp v Me(tables_at_frame mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Qz10a6.

Module Qz10a7.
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
Import Qz978 Qz337 Qz1c.
Lemma withdraw_reset_count {F}(s t:state 64 F)bo arr idx w:
withdrawal_tables s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
pose proof S as(hp & a & d & e & H & Al & Hi & _).
apply(tables_across_journal_frame s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold heap_ptr_at;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Lemma normal_arithmetic_bind {F} root(start s t:state 64 F)key sh f args q:
code s=guest_table ->arithmetic_reader 8 f=true ->reached root start (DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(None,t) ->exists v en last,reached root start q en /\locals en=locals(set_var key v s) /\
evaluate(q,en)=(None,last) /\memory en=memory s /\globals en=globals s /\memaddrs en=memaddrs s /\be en=be s /\state_frame t=state_frame last /\clock t=clock last.
Proof.
intros C Read Site Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Nz;[discriminate Run|apply N.eqb_neq in Nz];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Get;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[apply andb_true_iff in Sh as[Sh Rt];apply bool_decide_spec in Sh,Rt|discriminate Run].
set(en:=set_var key v(set_locals(locals s)mid))in *;destruct(evaluate(q,en))as[r last]eqn:Tail;injection Run as -> <-.
exists v,en,last;split;[eapply reached_child;[exact Site|eapply continuation_run;[exists vs;exact(conj A(conj L Nz))|exact Get|exact Sh|exact Rt]]|].
split;[reflexivity|split;[exact Tail|]].
rewrite C in L;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt L (set_locals ls(dec_clock s))mid _ C Get)as Data.
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
injection Data as Mem G;exact(conj Mem(conj G(conj D(conj B(conj eq_refl eq_refl))))).
Qed.
End Qz10a7.

Module Qz10a8.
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
Theorem actual_row_credit input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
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
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(returned_discard_has_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(withdrawal_tables z bo arr idx w);exact(output_withdrawal_credit input ctxt s0 k out en z bo arr idx w addr lower v D Out Path(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
End Qz10a8.

Module Qz10a9.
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
Definition withdrawal_iteration:=match function_body guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
Theorem withdrawal_iteration_tables input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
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
assert(We:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w b en Mem G Dom Byte (tables_at_frame s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_row_credit input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
pose proof(withdraw_reset_count mid after bo arr idx w Mid Clear)as Cl.
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
apply(tables_at_frame last _ _ _ _ _ Exit);exact(tables_at_frame after last _ _ _ _ F Cl).
Qed.
End Qz10a9.

Module Qz10aa.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzd13 Qzd51 Qzd22 Qz1c3.
Import Qzce7 Qzd6e Qzd52 Qzd57.
Theorem initialized_output_storage_order input ctxt s0 k out p s bs buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out p s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)sk_key=Some(ValWord buf) ->w2n bs+168<=w2n buf.
Proof.
intros D start At Later B K;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Reach)as(key & Sk & owner & tab & Bs & Slot & Low & Gap & Fit & Empty).
pose proof(reached_trans _ _ _ _ _ _ Sub Later)as Full;pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & All & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),Bs in B;injection B as <-.
rewrite(proj2(reached_keeps_key _ _ All _ _ _ _ Cs Stable Full)),Sk in K;injection K as <-;lia.
Qed.
Corollary withdrawal_block_before_output input ctxt s0 k out p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo.
Proof.
intros D start At Later(hp & a & d & e & H & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & _).
pose proof(initialized_output_storage_order input ctxt s0 k out p s _ _ D At Later Bs Sk);lia.
Qed.
End Qz10aa.

Module Qz10ab.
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
Import Qzdcf.
Theorem withdrawal_set_owned_word {F}(s t:state 64 F)bo arr idx w dest key val ret b n cell:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_owned w bo arr b n ->contained_word b n cell ->memory t cell=memory s cell.
Proof.
intros M State Select Low High T K V Run Owned Inside.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In (address_table dest arrays)(withdrawal_table_list w a d e)).
{ destruct Select as[->|[->| ->]];[exists a|exists d|exists e];cbn[withdrawal_table_list List.In];auto. }
destruct Sel as(arrays & In);set(tab:=address_table dest arrays)in *.
assert(G:instance_group s hp(withdrawal_owned w bo arr)[tab])by(eapply same_table_members;[intros q [<-|[]];exact In|exact Gr]).
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds.
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) tab [] key val ret G ltac:(intros q []) Bounds
ltac:(intros x Read;destruct(withdrawal_key_segment w bo arr key Low High x Read)as(ptr & len & O & C);exists ptr,len;split;[left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia) Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
exact(Frame b n cell (or_introl Owned) Inside).
Qed.
Corollary withdrawal_set_before_block {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Dest Low High T K V Run Base End.
apply(withdrawal_set_owned_word s t bo arr idx w dest key val ret (n2w sourceBase)(w2n(w_bs w)-sourceBase)cell M W Dest Low High T K V Run).
- unfold withdrawal_owned,withdrawal_regions;auto 8.
- unfold contained_word;change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Import Qzdd7 Qz8f.
Lemma withdrawal_read_mark_older_word {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
f<>TransactionWrite ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(withdrawal_set_before_block en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qz10ab.

Module Qz10ac.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz662 Qz18 Qz5 Qz3 Qz1 Qz159 Qzc09 Qz4f Qzc08 Qz670 Qzc06 Qz378.
Open Scope N_scope.
Theorem set_before_instance {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
112<=w2n key ->w2n key+table_bytes r+7<=w2n(table_address r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,88<=w2n cell ->w2n cell+8<=w2n(table_address r) ->memory t cell=memory s cell.
Proof.
intros Ready H Al Lim Low High M T K V Run.
set(tab:=table_address r)in *.
set(prefix:=fun(b:word 64)(n:N)=>b=n2w 88 /\n=w2n tab-88).
assert(Base:w2n(n2w 88:word 64)=88)by reflexivity.
assert(End:w2n tab+88<=w2n hp)by(exact(proj2(instance_span s hp r tab 88 Ready (or_introl(conj eq_refl eq_refl))))).
assert(G:instance_group s hp prefix[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]] Ne;contradiction].
intros b n c k(-> & ->) Seg;left;destruct(instance_span s hp r c k Ready Seg);unfold tab in *;lia. }
destruct(insert_in_table_group s t hp prefix r [] key value ret G ltac:(intros q [])
ltac:(intros b n (-> & ->);lia)
ltac:(intros cell(j & Bound & ->);exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|];
unfold contained_word;rewrite(query_cell_address key (table_bytes r) j)by(pose proof(w2n_lt tab);lia);lia)
ltac:(pose proof(w2n_lt tab);lia) H Al Lim M T K V Run)as(stop & updated & _ & _ & _ & _ & Keep).
intros cell L R;apply(Keep (n2w 88)(w2n tab-88) cell);[left;split;reflexivity|unfold contained_word;lia].
Qed.
End Qz10ac.

Module Qz10ad.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1034 Qzdce Qzd6f Qzd6e Qzc09 Qzd6d Qzd57 Qzd52 Qz2ac Qzdd3 Qz81 Qz54 Qz18 Qz1e Qz159 Qz4f Qzd5b Qzc08 Qz670 Qz1 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz10ac Qzc09 Qzdcd Qzdcf.
Theorem withdrawal_set_before_target {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n cell ->w2n cell+8<=w2n dest ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Floor End.
destruct State as(hp & a & d & e & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & First & Second & Rd & Wr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr).
assert(Sel:exists arrays,List.In (address_table dest arrays)(withdrawal_table_list w a d e)).
{ destruct Dest as[->|[->| ->]];[exists a|exists d|exists e];cbn[withdrawal_table_list List.In];auto. }
destruct Sel as(arrays & In).
pose proof(proj1(proj1 Gr _ In))as Ready.
apply(set_before_instance s t hp (address_table dest arrays) key val ret Ready H Al Cap);try assumption.
- unfold sourceBase in Low;lia.
- change(w2n key+20+7<=w2n dest);destruct Dest as[->|[->| ->]];lia.
Qed.
Theorem withdrawal_tx_jset_word {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Start End.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & Blo & Log & Past & Gap & Fit & _ & _ & _ & Rd & Wr & Sg & Top & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;repeat destruct Mem as[<-|Mem];try contradiction;rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as W.
change(memory(state_frame t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell).
rewrite(withdrawal_set_before_target en fin bo arr idx w dest key val rv cell (path_mapped _ _ _ _ M Site)
W (or_intror Dest) Low High Te Ke Ve Call ltac:(lia) ltac:(destruct Dest as[->| ->];lia)).
apply Write;lia.
Qed.
Import extra.
Import panLang.
Import Qz1c6 Qzdd8 Qzdd7 Qz8f Qz8c Qzd4 Qz906 Qzdd5 Qz679.
Lemma withdraw_write_descriptor_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run After Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(withdrawal_tx_jset_word en z bo arr idx w _ addr val rv cell M S (or_intror eq_refl) Lo End eq_refl eq_refl eq_refl Body After Before).
Qed.
Lemma set_account_descriptor_word {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
change(memory(state_frame t)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End);exact(withdraw_write_descriptor_word s u bo arr idx w (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val cell M W Lo Hi A V Call After Before).
Qed.
Lemma set_account_call_descriptor_word {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->w2n(w_log w)+journal_bytes<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(set_account_descriptor_word en fin bo arr idx w addr val rv cell Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E After Before).
Qed.
End Qz10ad.

Module Qz10ae.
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
Import Qzdcf.
Import Qz10ad Qzdd7 Qz8f.
Lemma withdrawal_read_mark_before_target {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
f<>TransactionWrite ->88<=w2n cell ->w2n cell+8<=w2n(writer_table w f) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(withdrawal_set_before_target en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qz10ae.

Module Qz10af.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz10ae Qz1034 Qz10ab Qzdcf Qzd6f Qzd6e Qzc09 Qzd6d Qzd57 Qzd52 Qz18 Qz1e Qz159 Qz4f Qzd5b Qzc08 Qz670 Qz1 Qz5 Qz3 Qzc06 Qz378 Qz662.
Open Scope N_scope.
Definition withdrawal_block_gap {F}(s:state 64 F)w (bo:word 64):=forall hp arrays,
heap_ptr_at s hp ->instance_ready s hp(address_table(w_bt w)arrays) ->
forall b len,instance_segments(address_table(w_bt w)arrays)b len ->
w2n b+len<=w2n(w_log w) \/w2n bo<=w2n b.
Theorem withdrawal_block_set_word {F}(s t:state 64 F)bo arr idx w key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->withdrawal_block_gap s w bo ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")(w_bt w) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Gap Low Bound T K V Run Before After.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & Buf & Log & Past & Out & Tx & _ & _ & _ & Rd & Wr & Stor & Top & _ & _ & _ & _ & _ & _ & _ & Gr).
set(r:=address_table(w_bt w)a).
assert(Member:List.In r(withdrawal_table_list w a d e))by(left;reflexivity).
pose proof(proj1 Gr r Member)as(Ready & Old).
set(region:=fun(b:word 64)(n:N)=>withdrawal_owned w bo arr b n \/(b=w_log w /\n=w2n bo-w2n(w_log w))).
assert(G:instance_group s hp region[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]] Ne;contradiction].
intros b n c k [O|(-> & ->)] S;[exact(Old b n c k O S)|].
destruct(Gap hp a Hp Ready c k S);unfold segment_apart;lia. }
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds.
destruct(insert_in_table_group s t hp region r [] key val ret G ltac:(intros q [])
ltac:(intros b n [O|(-> & ->)];[exact(Bounds b n O)|change journal_bytes with 16777216 in Past;lia])
ltac:(intros x Read;destruct(withdrawal_key_segment w bo arr key Low Bound x Read)as(b & n & O & C);
exists b,n;split;[left;left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia) Hp Al Fit M T K V Run)
as(stop & new & H & A & Range & Group & Frame).
apply(Frame (w_log w)(w2n bo-w2n(w_log w)) cell);[left;right;auto|unfold contained_word;lia].
Qed.
Import extra.
Import panLang.
Import Qzdd7 Qz8f Qzdd5 Qz906 Qzd4 Qz679 Qz8c Qz1c6.
Lemma withdrawal_block_mark_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=BlockRead in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_block_gap s w bo ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Gap Base Before;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(withdrawal_block_set_word en z bo arr idx w addr val rv cell M S Gap Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End Qz10af.

Module Qz10b0.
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
Import Qz10ab Qz1098.
Import Qz10ae Qz10af.
Theorem withdrawal_optional_from_block_mark {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
88<=w2n cell ->w2n cell+8<=w2n(w_rd w) ->
(forall en f r,reached opt s (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
has_word en(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return r),f) ->
memory f cell=memory en cell) ->

(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before BlockMark Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(withdrawal_read_mark_before_target s u bo arr idx w TransactionRead keyexp one addr(n2w 1)cell M W Lo Hi A eq_refl Mark ltac:(discriminate) Base Before)as Keep.
rewrite <-Keep;pose proof(withdraw_write_return s u bo arr idx w TransactionRead keyexp one addr(n2w 1) M W Lo Hi A eq_refl Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- change(memory(state_frame t)cell=memory(state_frame u)cell);rewrite Frame;reflexivity.
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(tables_at_frame u m _ _ _ _ Frame U)as Wm.
pose proof(withdrawal_read_mark_before_target m z bo arr idx w TransactionRead keyexp one addr(n2w 1)cell Mm Wm Lo Hi Key eq_refl Again ltac:(discriminate) Base Before)as KeepZ.
pose proof(withdraw_write_return m z bo arr idx w TransactionRead keyexp one addr(n2w 1) Mm Wm Lo Hi Key eq_refl Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
change(memory(state_frame t)cell=memory(state_frame u)cell);rewrite Final,<-Frame;change(memory fin cell=memory m cell);rewrite <-KeepZ.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ change(memory(state_frame fin)cell=memory(state_frame z)cell);rewrite Same;reflexivity.
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(tables_at_frame z en _ _ _ _ Entry Zt)as We.
pose proof(withdraw_record_read en f bo arr idx w addr r Me We Lo Hi Ae Record)as Ft.
pose proof(BlockMark en f r Site We Ae Record)as Marked.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
pose proof(Witness before last v Visit(tables_at_frame f before _ _ _ _ Exit Ft)End Time)as WLast.
change(memory(state_frame fin)cell=memory(state_frame z)cell);rewrite Last,<-Entry;change(memory last cell=memory en cell);rewrite WLast.
change(memory(state_frame before)cell=memory en cell);rewrite Exit;exact Marked.
Qed.

Import SourceSemantics.
Import Qz450 Qzd14 Qzcee Qzab6 Qz23 Qz8e9.
Local Opaque guestAst guest_table.
Theorem initialized_withdrawal_optional_window input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bo ->w2n(w_log w)<=w2n cell ->
(forall en,reached opt s (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo) ->

FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Log Gaps Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OutputTop & ArrayTop & _ & _ & _ & ReadTop & _).
apply(withdrawal_optional_from_block_mark s t bo arr idx w addr cell rv Ms W Lo Hi Key);
[change(w2n sponge_frontier)with 2701132496 in Front;lia|lia| | |exact Run].
{ intros en f r Site Tables Addr Record.
destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(state_frame f)cell=memory en cell);rewrite(direct_return_frame _ _ _ _ Done).
exact(withdrawal_block_mark_word en marked bo arr idx w keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ Ms Site) Tables Lo Hi Addr eq_refl SetIt (Gaps en Site Tables) Log Before). }
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) opt s after_block_read en (proj1 Ms) ltac:(vm_compute;reflexivity) Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(witness_word_kept en last cell v (path_code _ _ (proj1 M) _ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia) Ne Below Front U P End ltac:(lia)) End).
Qed.
End Qz10b0.

Module Qz10b1.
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
Import Qz10ab Qz1098.
Import Qz10b0.
Theorem withdrawal_optional_earlier_word {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before Witness Run.
pose proof W as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Top & Rd & _).
apply(withdrawal_optional_from_block_mark s t bo arr idx w addr cell rv M W Lo Hi A);
[change sourceBase with 2701131776 in Base;lia|lia| |exact Witness|exact Run].
intros en f r Site Tables Addr Record.
destruct(returning_sequence(withdrawal_write_call BlockRead keyexp one)_ en f r eq_refl Record)as(marked & SetIt & Done).
change(memory(state_frame f)cell=memory en cell);rewrite(direct_return_frame _ _ _ _ Done).
exact(withdrawal_read_mark_older_word en marked bo arr idx w BlockRead keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ M Site) Tables Lo Hi Addr eq_refl SetIt ltac:(discriminate) Base Before).
Qed.
Import SourceSemantics.
Import Qz450 Qzd14 Qzcee Qzab6 Qz23 Qz8e9.
Local Opaque guestAst guest_table.
Theorem initialized_withdrawal_optional_word input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(withdrawal_optional_earlier_word s t bo arr idx w addr cell rv Ms W Lo Hi Key);[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Front;lia|exact Before| |exact Run].
intros en last v Visit State End Time.
destruct State as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) opt s after_block_read en (proj1 Ms) ltac:(vm_compute;reflexivity) Visit));exact Nib).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
exact(witness_word_kept en last cell v (path_code _ _ (proj1 M) _ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia) Ne Below Front U P End ltac:(lia)) End).
Qed.
End Qz10b1.

Module Qz10b2.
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
Import Qz10b1.
Theorem output_withdrawal_account_at_window input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(w2n cell+8<=w2n bo \/w2n cell+8<=w2n(w_bs w)) ->
(forall en z val,reached output_init out (function_body guestFn_get_account_optional)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return val),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time Upper Optional.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_optional input ctxt s0 k out en z bo arr idx w addr lower v D Out Here (tables_at_frame s en _ _ _ _ eq_refl W) Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Word:memory z cell=memory en cell).
{ apply(Optional en z v Here eq_refl (tables_at_frame s en _ _ _ _ eq_refl W) eq_refl Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
change(memory(state_frame t)cell=memory s cell);rewrite Exit,(direct_return_frame _ _ _ _ End);change(memory mid cell=memory en cell);rewrite <-Word;change(memory mid cell=memory b cell).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|reflexivity].
pose proof B as(hp & a & d & e & H & Al & Limit & Sk & J & Cap & Bs & Ts & Low & Gap & Lg & Bo & Arr & Floor & Bt & Lr & Lw & Ls & Lst & Top & _).
apply(empty_sender_call_frame b mid hp (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Next)) H Limit Call);destruct Upper;lia.
Qed.
End Qz10b2.

Module Qz10b3.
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
Import Qz10b1.
Import Qz10b2.
Theorem output_withdrawal_account_word input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Time Front Before Nib Below.
apply(output_withdrawal_account_at_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Time (or_intror Before)).
intros en z val Here Same Tables Key Get Cut.
apply(initialized_withdrawal_optional_word input ctxt s0 k en z bo arr idx w addr cell nib val lower D
(reached_trans _ _ _ _ _ _ Out Here) Tables Lo Hi Key Front Before);try assumption.
now rewrite Same.
Qed.
End Qz10b3.

Module Qz10b4.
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
Import Qz10ab.
Theorem withdrawal_jset_older_word {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M State Dest Lo Bound T K V Run Base Before Journal.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(withdrawal_set_before_block en fin bo arr idx w dest key val rv cell (path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call Base Before)as Out.
change(memory(state_frame t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell);rewrite Out.
pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;apply Write;lia.
Qed.
Import Qz906 Qzdd8 Qzdd7 Qz8f Qz8c Qzd4.
Lemma withdraw_write_word {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Base Before Journal;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);exact(withdrawal_jset_older_word en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before Journal).
Qed.
Lemma set_account_earlier_word {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
change(memory(state_frame t)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End);exact(withdraw_write_word s u bo arr idx w (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val cell M W Lo Hi A V Call Base Before Journal).
Qed.
Lemma set_account_call_word {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(set_account_earlier_word en fin bo arr idx w addr val rv cell Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E Base Before Journal).
Qed.
End Qz10b4.

Module Qz10b5.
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
Import Qz10a3 Qz10b4.
Import Qz10ad.
Definition withdrawal_write_window w (bo cell:word 64):=
(sourceBase<=w2n cell /\w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n(w_log w)+journal_bytes<=w2n cell /\w2n cell+8<=w2n bo).
Lemma set_account_window {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->
withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M W Low Bound Arg Value Run [(L & B & J)|(L & B)].
- exact(set_account_call_word s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B J).
- exact(set_account_call_descriptor_word s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B).
Qed.
Lemma withdrawal_destroy_window {F}(s t:state 64 F)bo arr idx w addr ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A Run Window.
destruct(returning_sequence(withdraw_call(strlit "destroy_storage")[Var Local(strlit "addr")]) _ s t ret eq_refl Run)as(u & Clear & Rest).
destruct(withdraw_unary s u (strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_storage) addr (proj1 M)ltac:(vm_compute;reflexivity) A Clear)as(en & fin & v & E & Key & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(tables_at_frame fin u _ _ _ _ Exit(withdraw_empty_destroy en fin bo arr idx w v Me(tables_at_frame s en _ _ _ _ Entry S)E))as U.
pose proof(destroy_storage_empty_frame en fin v Me(withdrawal_tables_empty _ _ _ _ _ (tables_at_frame s en _ _ _ _ Entry S))E)as Data;injection Data as Mem _.
assert(C:memory u cell=memory s cell)by(change(memory(state_frame u)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(f_equal(fun m=>m cell)Mem)).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Clear);exact A).
destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)]) _ u t ret eq_refl Rest)as(z & SetIt & End).
rewrite <-C;change(memory(state_frame t)cell=memory u cell);rewrite(direct_return_frame _ _ _ _ End);exact(set_account_window u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) cell (mapped_preserved _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt Window).
Qed.
Theorem withdrawal_commit_window {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_write_window w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A V Run Window;destruct(returning_sequence(withdraw_call(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")]) _ s t ret eq_refl Run)as(u & Write & Rest).
pose proof(set_account_call_tables s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a")) M S Lo Hi A V Write)as U.
pose proof(set_account_window s u bo arr idx w addr val (Var Local(strlit "addr"))(Var Local(strlit "a"))cell M S Lo Hi A V Write Window)as Word.
pose proof(mapped_preserved _ _ _ _ Write M)as Mu.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Write);exact A).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & v & mid & last & Args & L & Call & Tail & ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w u b Mem G D B U)).
assert(Ab:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q b last ret eq_refl Tail)as(z & Test & End)end.
change(memory(state_frame last)cell=memory s cell);rewrite(direct_return_frame _ _ _ _ End),<-Word.
assert(Bword:memory b cell=memory u cell)by(change(memory mid cell=memory u cell);exact(f_equal(fun m=>m cell)Mem)).
rewrite <-Bword;change(memory z cell=memory b cell).
destruct(if_or_skip _ _ _ _ Test)as[(bit & _ & _ & Destroy)| ->];[|reflexivity].
destruct(withdraw_unary b z (strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(function_body guestFn_destroy_account)addr (proj1 Mb)ltac:(vm_compute;reflexivity) Ab Destroy)as(en & fin & v0 & E & Addr & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mb).
change(memory(state_frame z)cell=memory(state_frame b)cell);rewrite Exit,<-Entry;exact(withdrawal_destroy_window en fin bo arr idx w addr v0 cell Me(tables_at_frame b en _ _ _ _ Entry Up)Lo Hi Addr E Window).
Qed.
End Qz10b5.

Module Qz10b6.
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
Import Qz10b3 Qz10b5.
Theorem output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->withdrawal_write_window w bo cell ->
(forall en z ret,reached output_init out (function_body guestFn_get_account)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->has_word en(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Before Window Getter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold has_word in Akey;rewrite Akey in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
change(evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached output_init out after_account_lookup b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(output_withdrawal_account input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter (tables_at_frame s _ _ _ _ _ eq_refl Input) Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
assert(Wz:memory z cell=memory s cell).
{ apply(Getter _ z ret Enter eq_refl (tables_at_frame s _ _ _ _ _ eq_refl Input) eq_refl Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(tables_at_frame z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp & block_arrays & read_arrays & write_arrays & H & Al & Hi & _).
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(copied_account_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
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
assert(Fm:deposit_heap_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G & Old);apply(tables_across_journal_frame b mid bo arr idx w hp(heap_next hp(n2w 56)) State H).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[withdrawal_globals List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x OldBound _;exact(Old x OldBound). }
assert(Kb:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0 & ls0 & rt0 & val0 & f0 & _ & _ & _ & Loc).
assert(Ku:has_word u(strlit "addr")addr)by(unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:has_word st(strlit "addr")addr)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(store_keeps_bindings _ _ _ _ StoreRun))as Lmid.
destruct(returning_sequence(withdraw_call(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) _ mid post rv eq_refl After)as(n & Commit & R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(withdraw_binary mid n (strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a")) commit_body addr hp (proj1 Mm)ltac:(vm_compute;reflexivity) ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en & f & v & Ev & K & Val & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
assert(Bhp:w2n cell+8<=w2n hp).
{ pose proof State as(hp0 & a0 & d0 & e0 & H0 & Al0 & Lim0 & _ & _ & _ & _ & _ & _ & _ & _ & Gap0 & Fit0 & _ & _ & Btop & Lr & Lw & Ls & Lst & Top & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;lia. }
pose proof(proj2 Fm cell Bhp)as Wmid.
change(memory(state_frame t)cell=memory s cell);rewrite End,Finish,(direct_return_frame _ _ _ _ R),Exit.
change(memory f cell=memory s cell);rewrite <-Wz.
change(memory f cell=memory b cell);rewrite <-Wmid.
change(memory f cell=memory(state_frame mid)cell);rewrite <-Entry.
exact(withdrawal_commit_window en f bo arr idx w addr hp v cell Me(tables_at_frame mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev Window).
Qed.
End Qz10b6.

Module Qz10b7.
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
Import Qz10b3.
Import Qz10b6 Qz10b5.
Theorem output_withdrawal_credit_word input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Front Before Journal Nib Below.
apply(output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site Input Order Lo HiKey Akey U P Run Cut ltac:(lia)).
- left;split;[|exact(conj Before Journal)].
change(w2n sponge_frontier)with 2701132496 in Front;change sourceBase with 2701131776;lia.
- intros en z ret Enter Name Tables Addr Look Time.
apply(output_withdrawal_account_word input ctxt s0 k out en z bo arr idx w addr cell nib lower ret D Out Enter Tables Order Lo HiKey Addr U P Look Time);try assumption.
now rewrite Name.
Qed.
End Qz10b7.

Module Qz10b8.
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
Import Qz10b3 Qz10b5.
Import Qz10b6 Qz10b2 Qz10b0 Qz10af.
Theorem withdrawal_credit_from_block_mark input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->
w2n(w_log w)+journal_bytes<=w2n cell ->w2n sponge_frontier<=w2n cell ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
(forall en,reached output_init out (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Cut End Log Front Nib Below Gaps.
apply(output_withdrawal_credit_window input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Cut End (or_intror(conj Log End))).
intros getter z ret Here Same Tables Key Get Time.
apply(output_withdrawal_account_at_window input ctxt s0 k out getter z bo arr idx w addr cell lower ret D Out Here Tables Order Lo Hi Key U P Get Time (or_introl End)).
intros en fin value At Ge Te Ae Read Tfin.
apply(initialized_withdrawal_optional_window input ctxt s0 k en fin bo arr idx w addr cell nib value lower D
(reached_trans _ _ _ _ _ _ Out At) Te Lo Hi Ae Front End ltac:(lia));try assumption.
- intros x Visit Wx;exact(Gaps x (reached_trans _ _ _ _ _ _ At Visit) Wx).
- now rewrite Ge,Same.
Qed.
End Qz10b8.

Module Qz10b9.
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
Import Qz10b7 Qz10a8.
Import Qz10b8 Qz10af.
Definition withdrawal_observed_cell {F}(out:state 64 F)bo arr idx w (cell:word 64):=
(w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n cell+8<=w2n bo /\w2n(w_log w)+journal_bytes<=w2n cell /\
forall en,reached output_init out (function_body guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
withdrawal_block_gap en w bo).
Theorem actual_row_credit_word_observed input ctxt s0 k out s t bo arr idx w rows j count lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
has_word s(strlit "w")(indexed_word rows(n2w j)44) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time Front Window Nib Below.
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
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,withdraw_call;apply called_run with(rt:=One);exists [ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(returned_discard_has_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
change(memory z cell=memory en cell);destruct Window as[(Before & Journal)|(EndCell & Log & Gaps)].
- exact(output_withdrawal_credit_word input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time Front Before Journal Nib Below).
- exact(withdrawal_credit_from_block_mark input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(tables_at_frame s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time EndCell Log Front Nib Below Gaps).
Qed.

Import Qz10a7 Qz10a8 Qz337 Qz1c Qz26.
Import Qz10a9.
Theorem withdrawal_iteration_word_observed input ctxt s0 k out s t bo arr idx w rows j n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time Front Window Nib Below.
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
assert(We:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w b en Mem G Dom Byte (tables_at_frame s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached output_init out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(Ne:FLOOKUP(globals en)nibble_key=Some(ValWord nib))by(rewrite G;exact Nib).
pose proof(actual_row_credit_word_observed input ctxt s0 k out en mid bo arr idx w rows j n lower cell nib D Out At We Order Lo Span Live R U P Credit Cut Front Window Ne Below)as Mid.
destruct(seq_done _ _ _ _ Rest)as(after & Clear & Inc).
assert(Cm:memory after=memory mid).
{ rewrite evaluate_eqn in Clear;cbn[evaluate_body eval]in Clear;destruct(is_valid_value _ _ _ _)in Clear;[injection Clear as <-;reflexivity|discriminate Clear]. }
assert(F:state_frame last=state_frame after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-;reflexivity|discriminate Inc]. }
lazymatch type of Exit with state_frame ?x=_=>change(memory(state_frame x)cell=memory s cell)end;rewrite Exit,F;change(memory after cell=memory b cell);rewrite Cm,Mid,Mem;reflexivity.
Qed.

Import Qz10a9 Qz5f3.
Import Qzab6.
Theorem withdrawal_loop_earlier_word_observed input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n sponge_frontier<=w2n cell ->withdrawal_observed_cell out bo arr idx w cell ->w2n nib+64<=w2n cell ->
forall s t j,reached output_init out (While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->has_word s(strlit "wd")rows ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Window Below s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j Site W Rows Iw Nw Bound Run Time Nib;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;reflexivity].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(payload_guard_bound s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(byte_flow_sound withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_tables input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower D Out Here (tables_at_frame s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(nested_stride_sound(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(nested_stride_sound(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(nested_stride_sound(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
pose proof(withdrawal_iteration_word_observed input ctxt s0 k out (dec_clock s) mid bo arr idx w rows j n lower cell nib D Out Here (tables_at_frame s _ _ _ _ _ eq_refl W) Order Lo Size Live Rows Iw U P Body ltac:(lia) Front Window Nib Below)as Keep.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code(dec_clock s)=guest_table)by(exact(path_code _ _ C0 _ _ (reached_trans _ _ _ _ _ _ Out Here))).
assert(Nm:FLOOKUP(globals mid)nibble_key=Some(ValWord nib))by(rewrite(run_keeps_key _ _ (proj1 nibble_key_checked)(withdrawal_iteration,dec_clock s) C eq_refl _ _ Body);exact Nib).
change(memory mid cell=memory s cell)in Keep;rewrite <-Keep;exact(IH (clock mid)L mid eq_refl t (j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia) Run Time Nm).
Qed.
End Qz10b9.

Module Qz10ba.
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
Import Qz10a9.
Import Qz5f3 Qz4d Qz10aa Qzdc9 Qzce0 Qz8de.
Import Qzd41.
Definition withdrawal_inputs {F} := @Qzd41.withdrawal_inputs F.
Definition withdrawal_merge:=withdraw_call(strlit "incorporate_tx_into_block")[].
Lemma returning_input_decl {F} root(start s t:state 64 F)key sh e q ret:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists v z,eval s e=Some v /\reached root start q(set_var key v s) /\evaluate(q,set_var key v s)=(Some(panSem.Return ret),z) /\t=leave_local s z key.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & z & V & _ & A & E).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x & y & X & Y & ->);rewrite V in X;injection X as <-;rewrite E in Y;injection Y as <-;exists v,z;auto.
Qed.
Lemma withdrawal_field_read {F}(s:state 64 F)pl off value v:has_word s(strlit "pl")pl ->gas_cell s pl off=panSem.Word value ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "pl");Const(n2w off)]))=Some v ->v=ValWord value.
Proof.
intros P W;cbn[eval extra.OPT_MMAP];rewrite P;change(mem_load One(pl+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v ->v=ValWord value).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _);[unfold gas_cell in W;rewrite W;intros [= <-];reflexivity|discriminate].
Qed.
Import Qz10b9 Qzab6.
End Qz10ba.

Module Qz10bb.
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
Import Qz10a9.
Import Qz5f3 Qz4d Qz10aa Qzdc9 Qzce0 Qz8de.
Import Qzd41.
Import Qz10ba.
Definition withdrawal_inputs {F} := @Qz10ba.withdrawal_inputs F.
Definition withdrawal_merge:=Qz10ba.withdrawal_merge.
Definition returning_input_decl {F} := @Qz10ba.returning_input_decl F.
Definition withdrawal_field_read {F} := @Qz10ba.withdrawal_field_read F.
End Qz10bb.

Module Qz10bc.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz17b Qz17a Qz378 Qz32a Qz627 Qz628 Qz5ff Qz8f Qzde Qze3.

Import Qz629 Qz64e.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qz318.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Import Qz6fe Qz1097 Qz1039 Qz1038 Qzd6e Qz1096 Qz1095 Qz1094 Qz4d Qz1c6 Qz1032 Qze3 Qz1e Qz184 Qz17c Qzad2.
Definition withdrawal_account_changes:=map strlit ["idx_start_account";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition account_scan_writer f:=listed_builder_call builder_readers f ||listed_builder_call withdrawal_account_changes f.






Import Qz10bb Qz5f3 Qz6a5 Qz8c5 Qz8eb Qz2ac.
End Qz10bc.

Module Qz10bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qze78 Qz318 Qz649 Qz31f Qz31e Qz81 Qze1 Qz3 Qz5 Qz648 Qz1 Qz629 Qz10bc Qz1082 Qz1084 Qz5bf Qz3ad.
Definition vector_names:=map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition vector_bodies:=map function_body [guestFn_add_balance_change;guestFn_add_nonce_change;guestFn_add_code_change;guestFn_bal_remove_change].
Definition vector_family:=Eval vm_compute in call_closure 5000 [] vector_names.
Definition vector_member(f:funname):=existsb(fun g=>bool_decide(g=f))vector_family.
Definition not_accounts_set(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(match args with Var Global k::_=>bool_decide(k=strlit "bal_accounts")|_=>false end)
|_=>false end.
Definition delete_start(p:prog 64):=match p with
|Dec k _ _(Dec t _ _(DecCall l _ f _ (Seq(If _ _ _) _)))=>
bool_decide(k=strlit "klen") && bool_decide(t=strlit "stride") && bool_decide(l=strlit "leaf") && bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Definition vector_start(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "bal_ensure_account") || bool_decide(f=strlit "htab_get")
|_=>false end.
Example vector_calls_checked:
forallb(excluded_entry not_accounts_set vector_member)(functions guestAst)=true /\
forallb(excluded_entry delete_start vector_member)(functions guestAst)=true /\
forallb(excluded_entry vector_start Qz3ad.writer_family)(functions guestAst)=true /\
delete_start(function_body guestFn_htab_del)=true /\
forallb(fun p=>excludes_site not_accounts_set vector_member p &&excludes_site delete_start vector_member p &&
vector_start p &&output_tail_floor_check p &&negb(setter_header p))vector_bodies=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma skip_index_vector:~List.In(strlit "idx_start_account")builder_vector_changes.
Proof. intros [E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Lemma skip_code_vector:~List.In(strlit "get_code")builder_vector_changes.
Proof. intros [E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Local Opaque functions guestAst guest_table.
Lemma account_vector_body f(vs:list(panSem.v 64))p ls rt:List.In f withdrawal_account_changes ->List.In f builder_vector_changes ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->List.In p vector_bodies.
Proof.
intros Name V Look;destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(False_rect _ (skip_index_vector V)).
- exact(False_rect _ (skip_code_vector V)).
- lookup_merge_table_body Look (function_body guestFn_add_balance_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_add_nonce_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_add_code_change);cbn[vector_bodies List.map List.In];tauto.
- lookup_merge_table_body Look (function_body guestFn_bal_remove_change);cbn[vector_bodies List.map List.In];tauto.
Qed.
Lemma vector_body_facts p:List.In p vector_bodies ->
excludes_site not_accounts_set vector_member p=true /\excludes_site delete_start vector_member p=true /\
vector_start p=true /\output_tail_floor_check p=true /\setter_header p=false.
Proof.
intros I;destruct vector_calls_checked as(_ & _ & _ & _ & All);rewrite forallb_forall in All;specialize(All _ I).
repeat rewrite Bool.andb_true_iff in All;destruct All as((((A & B) & C) & D) & E);apply Bool.negb_true_iff in E;tauto.
Qed.

Lemma vector_no_delete {F} p(s u:state 64 F):
List.In p vector_bodies ->code s=guest_table ->~reached p s (function_body guestFn_htab_del)u.
Proof.
intros P C At;destruct vector_calls_checked as(_ & Safe & _ & Yes & _).
destruct(vector_body_facts p P)as(_ & Check & _).
pose proof(excluded_reach _ _ Safe p s _ u C Check At);congruence.
Qed.
End Qz10bd.

Module Qz10be.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz627 Qz1.
Import words.
Import asm.
Import Qz652 Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_header(p:prog 64):=match p with
|Dec k One (panLang.Load One (Op asm.Add [Var Local src;panLang.Const off])) (Dec i One _ (Seq(While _ _) _)) =>
bool_decide(k=strlit "cap" /\src=strlit "src" /\off=n2w 24 /\i=strlit "i")
|_=>false end.
Definition named_union f:=bool_decide(f=strlit "htab_union_into").


Local Opaque guest_table evaluate guestAst.
End Qz10be.

Module Qz10bf.
Import Base.
Import words.
Import panSem.
Import Qzc08 Qzd4 Qz159 Qzefe Qz670 Qzc06 Qz378 Qze97 Qz4a Qz4f.
Import Ast.
Import mlstring.
Import string.
Import Qz5 Qz3 Qz6aa Qz159 Qze97 Qz1 Qz18 Qz1e.
Open Scope N_scope.
Definition separated_row_word (hp:word 64) r (word_address:word 64):=
let a:=table_arrays_at r in
exists base bytes,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp /\
table_outside_segment base bytes (table_address r)(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(Qzc08.table_stride r) /\contained_word base bytes word_address.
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
End Qz10bf.

Module Qz10c0.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz627 Qz1.
Import words.
Import asm.
Import Qz652 Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz10be Qz649.
Import Qz54 Qzef.
Import list.
Import Qz655 Qz629 Qz44a.
Import Qz1033 Qz1032 Qz10bf Qzc08 Qz184 Qz159 Qze97 Qz1 Qzd4 Qz1e Qz18 Qz4f Qz2ac.
Import Qz1039 Qzd6e Qz378.
Import Qz103a.
Definition pinned_destination_layout {F}(en:state 64 F) ts cell pins dst:=
exists (hp:word 64) r,table_address r=dst /\heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\
forall a,pinned_word ts cell pins a ->separated_row_word hp r a.


Lemma pinned_set_frame {F}(en z:state 64 F)ts cell pins dst key value ret:
mapped en ->pinned_destination_layout en ts cell pins dst ->
has_word en(strlit "t")dst ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(setter,en)=(Some(panSem.Return ret),z) ->forall a,pinned_word ts cell pins a ->memory z a=memory en a.
Proof.
intros M (hp & r & <- & H & Fit & Ready & Sep) T K V Run a Own.
exact(separated_row_set_word en z hp r key value ret a Ready H Fit M T K V Run (Sep a Own)).
Qed.
End Qz10c0.

Module Qz10c1.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz627 Qz1.
Import words.
Import asm.
Import Qz652 Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz10be Qz649.
Import Qz54 Qzef.
Import list.
Import Qz655 Qz629 Qz44a.
Import Qz1033 Qz1032 Qz10bf Qzc08 Qz184 Qz159 Qze97 Qz1 Qzd4 Qz1e Qz18 Qz4f Qz2ac.
Import Qz1039 Qzd6e Qz378.
Import Qz103a.
Import Qz10c0 Qze99 Qzc06 Qz4a Qz670.
Lemma pinned_layout_from_group {F}(en:state 64 F)hp owns rows target ts cell pins:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->reusable_instance_group en hp owns rows ->List.In target rows ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns ts 72 ->(exists b n,owns b n /\contained_word b n cell) ->
(forall off tab,List.In(off,tab)pins ->off+8<=72 /\tab<>table_address target /\
exists peer,List.In peer rows /\table_address peer=tab) ->
pinned_destination_layout en ts cell pins(table_address target).
Proof.
intros Hp Fit (Ready & Apart) Member Bounds Tx (base & bytes & Prior & InCell) Pins.
destruct(Ready target Member)as(Live & Frame);exists hp,target;split;[reflexivity|split;[exact Hp|split;[exact Fit|split;[exact Live|]]]].
intros addr [->|[->|(off & tab & Pin & [->| ->])]].
- exists base,bytes;destruct(Bounds _ _ Prior)as(L & Size & Top);split;[exact L|split;[exact Size|split;[exact Top|split;[apply(proj1(apart_as_segments _ _) Frame);exact Prior|exact InCell]]]].
- destruct(Bounds _ _ Tx)as(L & Size & Top);exact(owned_row_slot hp target owns ts 72 16 Frame Tx L Size Top ltac:(lia)).
- destruct(Bounds _ _ Tx)as(L & Size & Top);destruct(Pins _ _ Pin)as(Slot & _);exact(owned_row_slot hp target owns ts 72 off Frame Tx L Size Top Slot).
- destruct(Pins _ _ Pin)as(_ & Ne & peer & In & <-).
pose proof(proj1(Ready peer In))as(L & Width & Wide & Content).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
destruct(reusable_table_contents_segments en hp _ _ _ _ Content L Wide _ _ Head)as(Base & Size & Top).
exact(owned_row_slot hp target (instance_segments peer)(table_address peer)88 24
(Apart target peer Member In ltac:(congruence)) Head Base Size Top ltac:(lia)).
Qed.
End Qz10c1.

Module Qz10c2.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz627 Qz1.
Import words.
Import asm.
Import Qz652 Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz10be Qz649.
Import Qz54 Qzef.
Import list.
Import Qz655 Qz629 Qz44a.
Import Qz1033 Qz1032 Qz10bf Qzc08 Qz184 Qz159 Qze97 Qz1 Qzd4 Qz1e Qz18 Qz4f Qz2ac.
Import Qz1039 Qzd6e Qz378.
Import Qz103a Qz103b.
Import Qz10c0 Qze99 Qzc06 Qz4a Qz670.
Import Qz10c1 Qzd60 Qzc0c Qz8c5 Qz6a5 Qz6aa.
Definition record_pointer {F}(en:state 64 F)base off:word 64:=
match gas_cell en base off with Word ptr=>ptr end.
Lemma bound_row_addresses {F}(en:state 64 F)base specs items:
List.Forall2(represents_block_row en base)specs items ->
map (record_pointer en base)(map record_offset specs)=map table_address items.
Proof.
intros Rows;induction Rows as[|spec item rest more ((Dom & Slot) & Width & Stride) Bind IH];[reflexivity|].
cbn[map];unfold record_pointer at 1;rewrite Slot,IH;reflexivity.
Qed.
Lemma distinct_mapped_members {A B:Type}(f:A->B)xs x y:List.NoDup(map f xs) ->List.In x xs ->List.In y xs ->
f x=f y ->x=y.
Proof.
induction xs as[|h tl IH];cbn;[tauto|].
intros ND X Y E;inversion ND as[|? ? Fresh Rest];subst.
destruct X as[<-|X],Y as[<-|Y];auto.
- exfalso;apply Fresh;rewrite E;apply in_map;exact Y.
- exfalso;apply Fresh;rewrite <-E;apply in_map;exact X.
Qed.
Definition code_peer_rows (pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off [24;32;48].

Lemma withdrawal_code_peer_rows pins:
map fst pins=[24;32;48] ->code_peer_rows pins.
Proof.
intros Offsets off tab Present;rewrite <-Offsets;exact(in_map fst pins (off,tab) Present).
Qed.

Lemma code_peer_transaction_rows pins:code_peer_rows pins ->pinned_transaction_rows pins.
Proof.
intros Peers off tab Present.
destruct(Peers off tab Present)as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma pinned_bound_tx_code_peers {F}(en:state 64 F)tx pins fresh:
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.NoDup(map table_address fresh) ->
code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall off tab,List.In(off,tab)pins ->
off+8<=72 /\tab<>record_pointer en tx 40 /\exists peer,List.In peer fresh /\table_address peer=tab.
Proof.
intros Bind ND Offsets Slots off tab In.
pose proof(bound_row_addresses en tx _ _ Bind)as Rows.
pose proof(Offsets off tab In)as O.
assert(Here:List.In off(map record_offset tx_rows))by(destruct O as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Val:record_pointer en tx off=tab)by(unfold record_pointer;now rewrite(Slots _ _ In)).
split;[destruct O as[<-|[<-|[<-|[]]]];lia|split].
- intros Same;rewrite <-Rows in ND.
assert(E:off=40)by(apply(distinct_mapped_members (record_pointer en tx) (map record_offset tx_rows) off 40 ND Here ltac:(vm_compute;tauto));congruence).
destruct O as[<-|[<-|[<-|[]]]];discriminate E.
- assert(Mem:List.In tab(map table_address fresh))by(rewrite <-Rows,<-Val;apply in_map;exact Here).
apply in_map_iff in Mem as(peer & Eq & Peer);exists peer;auto.
Qed.
End Qz10c2.

Module Qz10c3.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz627 Qz1.
Import words.
Import asm.
Import Qz652 Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz10be Qz649.
Import Qz54 Qzef.
Import list.
Import Qz655 Qz629 Qz44a.
Import Qz1033 Qz1032 Qz10bf Qzc08 Qz184 Qz159 Qze97 Qz1 Qzd4 Qz1e Qz18 Qz4f Qz2ac.
Import Qz1039 Qzd6e Qz378.
Import Qz103a.
Import Qz10c0 Qze99 Qzc06 Qz4a Qz670.
Import Qz10c1 Qzd60 Qzc0c Qz8c5 Qz6a5 Qz6aa.
Import Qz10c2 Qzd64 Qzd5e Qzd5d Qz8c3 Qzd5c.
Lemma distinct_app_members {A:Type}(xs ys:list A):List.NoDup(xs++ys) ->
List.NoDup ys /\(forall x,List.In x xs -> ~List.In x ys).
Proof.
induction xs as[|h tl IH];cbn;intros ND;[split;[exact ND|tauto]|].
inversion ND as[|? ? None Rest];subst;destruct(IH Rest)as(End & Disjoint).
split;[exact End|intros x [<-|In] Right;[apply None;apply in_or_app;auto|exact(Disjoint x In Right)]].
Qed.
Lemma pinned_group_destination_for_code_peers {F}(en:state 64 F)hp owns old fresh tx cell pins tab:
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->reusable_instance_group en hp owns(old++fresh) ->
List.NoDup(map table_address(old++fresh)) ->List.Forall2(represents_block_row en tx)tx_rows fresh ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
owns tx 72 ->(exists b n,owns b n /\contained_word b n cell) ->
code_peer_rows pins ->(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
(List.In tab(map table_address old) \/ tab=record_pointer en tx 40) ->
pinned_destination_layout en tx cell pins tab.
Proof.
intros Hp Fit G ND Rows Bounds Tx Prior Offsets Slots Dest.
rewrite map_app in ND;destruct(distinct_app_members _ _ ND)as(Fresh & Cross).
pose proof(pinned_bound_tx_code_peers en tx pins fresh Rows Fresh Offsets Slots)as P.
assert(Bind:tab=record_pointer en tx 40 ->List.In tab(map table_address fresh)).
{ intros ->;rewrite <-(bound_row_addresses en tx _ _ Rows);apply in_map;vm_compute;tauto. }
assert(Any:List.In tab(map table_address(old++fresh))).
{ rewrite map_app;apply in_or_app;destruct Dest as[D|D];[left;exact D|right;exact(Bind D)]. }
apply in_map_iff in Any as(target & E & Mem);rewrite <-E.
refine(pinned_layout_from_group en hp owns _ target tx cell pins Hp Fit G Mem Bounds Tx Prior _).
intros off p Pin;destruct(P off p Pin)as(Size & Ne & peer & In & Ptr).
split;[exact Size|split;[|exists peer;split;[apply in_or_app;auto|exact Ptr]]].
intros Same;destruct Dest as[OldPtr|Code];[|congruence].
apply(Cross tab OldPtr);rewrite <-E,<-Same,<-Ptr;apply in_map;exact In.
Qed.
End Qz10c3.

Module Qz10c4.
Import Qz8b7.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz627 Qz1.
Import words.
Import asm.
Import Qz652 Qz1.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz10be Qz649.
Import Qz54 Qzef.
Import list.
Import Qz655 Qz629 Qz44a.
Import Qz1033 Qz1032 Qz10bf Qzc08 Qz184 Qz159 Qze97 Qz1 Qzd4 Qz1e Qz18 Qz4f Qz2ac.
Import Qz1039 Qzd6e Qz378.
Import Qz103a.
Import Qz10c0 Qze99 Qzc06 Qz4a Qz670.
Import Qz10c1 Qzd60 Qzc0c Qz8c5 Qz6a5 Qz6aa.
Import Qz10c2 Qzd64 Qzd5e Qzd5d Qz8c3 Qzd5c.
Import Qz10c3.
Definition withdrawal_group {F}(en:state 64 F)bs tx cell:=
exists hp owns old fresh,heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_group en hp owns(old++fresh) /\
List.NoDup(map table_address(old++fresh)) /\List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row en tx)tx_rows fresh /\(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
owns bs 80 /\owns tx 72 /\(exists b n,owns b n /\contained_word b n cell).
Theorem withdrawal_group_seed {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->
withdrawal_group en bs tx cell.
Proof.
intros(hp & old & fresh & H & _ & Hi & Order & _ & _ & _ & B & T & Unique & Gr & Bounds) Low High.
exists hp, (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx),old,fresh.
split;[exact H|split;[exact Hi|split;[apply seed_runtime_group;exact Gr|split;[exact Unique|split;[exact B|split;[exact T|split;[exact Bounds|split;[|split]]]]]]]].
- left;left;auto.
- right;auto.
- exists(n2w 88),(w2n bs+80-88);split;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem withdrawal_group_field_for_code_peers {F}(en:state 64 F)bs tx cell pins tab:
withdrawal_group en bs tx cell ->code_peer_rows pins ->
(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
((exists off,List.In off(map record_offset block_rows) /\gas_cell en bs off=Word tab) \/gas_cell en tx 40=Word tab) ->
pinned_destination_layout en tx cell pins tab.
Proof.
intros(hp & owns & old & fresh & H & Fit & Group & ND & B & T & Bounds & Bs & Tx & Cell) Offsets Slots D.
apply(pinned_group_destination_for_code_peers en hp owns old fresh tx cell pins tab H Fit Group ND T Bounds Tx Cell Offsets Slots).
destruct D as[(off & In & Field)|Field].
- left;rewrite <-(bound_row_addresses en bs _ _ B).
assert(Ptr:record_pointer en bs off=tab)by(unfold record_pointer;now rewrite Field).
rewrite <-Ptr;apply in_map;rewrite map_app;apply in_or_app;auto.
- right;unfold record_pointer;now rewrite Field.
Qed.
End Qz10c4.

Module Qz10c5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c3 Qz1c6 Qz1 Qz4a Qz18 Qz6a5 Qzc08 Qzd4 Qz54 Qz6a4 Qz8c5 Qzc06 Qzd60 Qz10c2 Qzd64 Qz8f2 Qz10c4 Qz103a Qz10c0.
Open Scope N_scope.
Lemma mark_code_frame_for_peers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder cell pins:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Low High Offsets Bind addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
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
assert(Slots:forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab).
{ intros off tab In;change(gas_cell(state_frame en)tx off=Word tab);rewrite Entry;exact(Bind off tab In). }
pose proof(withdrawal_group_seed en bs pl rows n bo arr tx log builder cell Ge Low High)as Group.
pose proof(withdrawal_group_field_for_code_peers en bs tx cell pins (table_address item) Group Offsets Slots (or_intror Se))as Layout.
intros a Read;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(pinned_set_frame en fin tx cell pins _ addr (n2w 1) rv Me Layout T K V Body a Read).
Qed.
End Qz10c5.

Module Qz10c6.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qzc09 Qz6a5 Qzc08 Qz378 Qzc0c Qzc06 Qz6a4 Qzd60.
Import lemmas.
Lemma tx_member_scratch_words {F}(en:state 64 F)bs pl rows n bo arr tx log builder (scratch:word 64) off tab hp:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->List.In off(map record_offset tx_rows) ->off+8<=72 ->
gas_cell en tx off=Word tab ->
forall a,a=(tx+n2w off)%w \/a=(tab+n2w 24)%w ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns (h & old & fresh & H & A & Hi & BsFit & TxFit & Bs & Ts & B & T & Unique & Gr & Bounds)
Ptr0 (b & len & Buf & Lo & E) High Row Off Slot a Sel.
unfold heap_ptr_at in H;rewrite Ptr0 in H;injection H as <-;destruct Sel as[->| ->].
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply in_map_iff in Row as(spec & <- & In).
destruct(row_binding_member en tx _ _ spec T In)as(pre & peer & post & Eq & (_ & Field) & Size & Stride).
rewrite Slot in Field;injection Field as Ptr.
assert(Member:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer Member)as(Ready & Apart).
assert(Head:instance_segments peer(table_address peer)88)by(left;auto).
destruct(instance_span en hp peer _ _ Ready Head)as(Start & End).
destruct(Apart b len _ _ Buf Head)as[Left|Right].
all:rewrite <-Ptr in *;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz10c6.

Module Qz10c7.
Import Qz8b7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Import Qz103b.
Open Scope N_scope.
Import Qzc09 Qz6a5 Qzc08 Qz378 Qzc0c Qzc06 Qz6a4 Qzd60.
Import lemmas.
Import Qz103a Qz10c6.
Lemma pinned_scratch_geometry_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder (scratch:word 64)hp cell pins:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
(exists b len,owns b len /\w2n b<=w2n scratch /\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->w2n cell+8<=w2n scratch ->pinned_transaction_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell en tx off=Word tab) ->
forall a,pinned_word tx cell pins a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns Gr H Buf Below Old Offsets Slots a [->|[->|(off & tab & Pin & Sel)]].
- destruct Buf as(b & len & O & L & R);destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-;lia.
- destruct Gr as(h & _ & _ & P & _ & _ & _ & E & _);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Offsets off tab Pin)as Row.
exact(tx_member_scratch_words en bs pl rows n bo arr tx log builder scratch off tab hp Gr H Buf Below Row
(transaction_offset_room off Row) (Slots off tab Pin) a Sel).
Qed.
End Qz10c7.

Module Qz10c8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd6e Qzd6f Qzd57 Qzd52 Qzdcd Qzd64 Qzd5b Qzd60 Qz6a8 Qz6aa Qz8c5 Qz4f Qz159 Qz4a Qzd5d Qzd5e Qz670 Qzd4 Qz184.
Open Scope N_scope.
Import Qzc09 Qz6a5 Qzc08 Qz378 Qzc0c Qzc06 Qz6a4 Qzd60.
Import lemmas.
Import Qz103a Qz10c6.
Import Qz103b Qz10c7 Qzdef Qz8f2.
Lemma pinned_code_buffer_for_rows {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:
let buf:=block_key_address bs in active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
(forall off p,List.In(off,p)pins ->gas_cell en tx off=Word p) ->
forall a,pinned_word tx cell pins a ->w2n a+8<=w2n buf \/w2n buf+52<=w2n a.
Proof.
intros buf Gr Low High Before Offsets Slots a Pin;pose proof Gr as(hp & old & fresh & Ptr & Rest).
destruct(pinned_scratch_geometry_for_rows en bs pl rows n bo arr tx log builder buf hp cell pins Gr Ptr
(ex_intro _ buf(ex_intro _ 64(conj(active_key_region bs pl rows n bo arr tx log builder)(conj(N.le_refl _)(N.le_refl _)))))
High ltac:(lia) Offsets Slots a Pin)as(_ & Away);lia.
Qed.
End Qz10c8.

Module Qz10c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz8c3 Qz1c6 Qz1 Qzd4 Qz18 Qzd64 Qzdf1 Qzdef Qz8f2 Qz103a Qz10c2 Qz10c5 Qz10c8 Qz4f5 Qzcde Qz2ac Qz55 Qzcdf Qz67 Qzef Qz3b5 Qz173 Qzdee Qz16a Qz150.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem active_code_preserves_pins {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->code_peer_rows pins ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Lc Hc Offsets Slots Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros a _;now rewrite(f_equal fst Data:memory t=memory s).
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
assert(BeforeWords:forall a,pinned_word tx cell pins a ->memory z a=memory s a).
{ intros a Pin;rewrite <-(f_equal fst Before:memory en=memory s);apply Around.
exact(pinned_code_buffer_for_rows s bs pl rows n bo arr tx log builder cell pins G Lo Floor Hc (code_peer_transaction_rows pins Offsets) Slots a Pin). }
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
assert(SlotsU:forall off tab,List.In(off,tab)pins ->gas_cell u tx off=Word tab).
{ intros off tab I;unfold gas_cell;change(memory z (tx+n2w off)%w=Word tab);rewrite BeforeWords;[exact(Slots off tab I)|right;right;exists off,tab;auto]. }
pose proof(mark_code_frame_for_peers u mid bs pl rows n bo arr tx log builder cell pins Mu Gz0 Lc Hc Offsets SlotsU ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as W.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
intros a Pin;rewrite(f_equal fst All:memory t=memory mid),(W a Pin);exact(BeforeWords a Pin).
Qed.

Theorem active_withdrawal_code_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
(forall off tab,List.In(off,tab)pins ->gas_cell s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Key Lo High C Before Offsets Slots Run.
exact(active_code_preserves_pins s t bs pl rows n bo arr tx log builder cell pins ret M G Key Lo High C Before (withdrawal_code_peer_rows pins Offsets) Slots Run).
Qed.
End Qz10c9.

Module Qz10ca.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz17b Qz17a Qz378 Qz32a Qz627 Qz628 Qz5ff Qz8f Qzde Qze3.

Import Qz629 Qz64e.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Import Qz318.
Local Abbreviation builder_body := (function_body guestFn_update_builder_from_tx).
Import Qz6fe Qz1097 Qz1039 Qz1038 Qzd6e Qz1096 Qz1095 Qz1094 Qz4d Qz1c6 Qz1032 Qze3 Qz1e Qz184 Qz17c Qzad2.
Import Qz10bc Qz103a Qz1c7.
Import Qz1091 Qz1084 Qz18 Qz2ac.
Definition pinned_snapshot (ts cell:word 64)(pins:list(N*word 64)) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=pinned_word ts cell pins;holds:=fun m=>forall a,pinned_word ts cell pins a ->m a=old a|}.
intros m m' Same H a P;exact(eq_trans(Same a P)(H a P)).
Defined.
Import Qz10c9 Qzd64 Qz8f2 Qzd4.
Open Scope N_scope.
End Qz10ca.

Module Qz10cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz334 Qz3ab.
Import Qz548 Qz541 Qz17f Qz14a Qz546 Qz14b Qz50 Qz68 Qz42 Qz81.
Import Qz54 Qz70a Qz591 Qz56f Qz151 Qz184 Qz166 Qz152 Qz4d Qz18a Qz544.
Import Qz70b Qz514 Qz189.
Import Qz378 Qz535 Qz14e Qzd4.
Import alignment byte.
Definition singleton_sender_cells (tab keys stride nodes leaf key:word 64)(a:word 64):Prop:=
(exists i,In i [0;8;32;40;56] /\a=(tab+n2w i)%w) \/a=node_field_word nodes leaf(n2w 24) \/
exists i,i<20 /\(a=byte_align(sender_leaf_key keys stride leaf+n2w i)%w \/a=byte_align(key+n2w i)%w).
Definition singleton_sender_view {F}(s:state 64 F) tab keys stride nodes leaf key:=
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 leaf /\valid_field s nodes leaf 24(n2w 160) /\
leaf<>n2w 0 /\~different_keys s(sender_leaf_key keys stride leaf)key 20.
Lemma singleton_view_index {F}(s:state 64 F) tab keys stride nodes leaf key accept:
singleton_sender_view s tab keys stride nodes leaf key ->accept nodes leaf ->resident_sender_index s tab key accept.
Proof.
intros(Size & Stride & Keys & Ns & Root & Tag & NZ & Same) Allowed.
exists keys,stride,nodes,leaf,(fun i=>i=leaf),(fun _:word 64=>n2w 160).
split;[exact Size|split;[exact Stride|split;[exact Keys|split;[exact Ns|split;[exact Root|split]]]]].
- intros i ->;split;[exact Tag|split;[lia|contradiction]].
- split;[reflexivity|intros i -> _;auto].
Qed.
Lemma singleton_view_frame {F}(s t:state 64 F) tab keys stride nodes leaf key:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,singleton_sender_cells tab keys stride nodes leaf key a ->memory t a=memory s a) ->
singleton_sender_view s tab keys stride nodes leaf key ->singleton_sender_view t tab keys stride nodes leaf key.
Proof.
intros Dom Endian Keep (Size & Stride & Keys & Ns & Root & [Tag InDom] & NZ & Equal).
assert(Header:forall i v,In i [0;8;32;40;56] ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v Listed [D W];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|left;exists i;auto]]. }
unfold singleton_sender_view;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split]]]]].
- split;[unfold node_link;rewrite Keep;[exact Tag|right;left;reflexivity]|rewrite Dom;exact InDom].
- split;[exact NZ|];intros(i & x & y & Bound & X & Y & D);apply Equal;exists i,x,y;split;[exact Bound|].
unfold loaded_byte,mem_load_byte in *;rewrite Dom,Endian,Keep in X by(right;right;exists i;auto).
rewrite Dom,Endian,Keep in Y by(right;right;exists i;auto);auto.
Qed.
Definition sender_snapshot (read:footprint)(old:word_heap):heap_assertion.
Proof.
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qz10cb.

Module Qz10cc.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz107a Qz1052.
Theorem allocated_builder_index_word {F}(storage:bool) root(start s t:state 64 F) a buf hp rv:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
reached root start(index_record_alloc storage)s ->has_word s(strlit "kb")buf ->
evaluate(index_record_alloc storage,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Buffer Away H Old High Setter At K Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & ptr & mid & last & Args & Look & Enter & Get & Post & Tail & End & _).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(heap_alloc_return _ mid (n2w(index_width storage)) ptr (path_code _ _ (proj1 M) _ _ Enter) eq_refl Get)as(base & Ptr & Grow & Hi & -> & Mem & G).
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow High);assert(Fit:w2n hp+index_width storage<=dimword 64)by(destruct storage;cbn[index_width] in *;change(w2n(n2w 32:word 64))with 32 in * || change(w2n(n2w 80:word 64))with 80 in *;pose proof(w2n_lt heap_limit);lia).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a).
transitivity(memory mid a);[|rewrite Mem;reflexivity].
refine(fill_index_record_apart storage root start a buf hp M Buffer Away Old Fit Setter _ _ rv Post _ (bind_same _ _ _) Tail).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
End Qz10cc.

Module Qz10cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Import Qz103b.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Definition withdrawal_index_alloc_sites {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab,reached alloc_body s setter en ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord tab) ->
exists h r,heap_ptr_at en h /\w2n h<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready en h r /\
forall a,(active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a) ->separated_row_word h r a.
Theorem active_index_allocation_for_rows {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder buf cell pins rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start alloc_body s ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->
has_word s(strlit "kb")buf ->pinned_transaction_rows pins ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
pinned_sources s tx pins ->withdrawal_index_alloc_sites s bs pl rows n bo arr tx log builder cell pins ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros M Base At Floor Prior Low Lo Hi K Off Group Pins Sites Run.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as C.
pose proof Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & _).
destruct(returning_marked_heap_floor alloc_body s t (w2n hp) rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range s).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max A)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(alloc_body,s)
At eq_refl _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
assert(Keep:forall xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall a,(active_record_cells bs tx(xs++ys)a \/pinned_word tx cell pins a) ->memory t a=memory s a).
{ intros xs ys X Y All a Owned.
assert(Geo:w2n a+8<=w2n hp /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a)).
{ destruct Owned as[[Bound|[Bound|(r & b & len & R & Seg & Cell)]]|Pin].
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- destruct(proj1 All r R)as(Ready & Apart);pose proof(instance_span s hp r b len Ready Seg)as Span.
pose proof(Apart _ _ _ _ Region Seg)as Away;unfold segment_apart in Away;unfold contained_word in Cell;lia.
- refine(pinned_scratch_geometry_for_rows s bs pl rows n bo arr tx log builder buf hp cell pins Group H _ Hi ltac:(lia) Off
(fun off tab I=>proj2(proj1(Pins off tab I))) a Pin).
exists base0,size0;split;[exact Region|lia]. }
refine(allocated_builder_index_word false alloc_body s s t a buf hp rv Ms ltac:(pose proof(w2n_lt tx);lia) (proj2 Geo) H (proj1 Geo) Max _ (reached_root _ _) K Run).
intros vs cmd ls rt en fin val Look Site Do;lookup_merge_table_body Look (function_body guestFn_htab_set).
destruct(builder_fill_setter_source false s en C Site)as(tab & key & value & Name & Tab & Key & Val).
destruct(Sites hp xs ys H X Y All en tab Site Name)as(top & r & Hp & Lim & <- & Ready & Sep).
exact(separated_row_set_word en fin top r key value val a Ready Hp Lim (path_mapped _ _ _ _ Ms Site) Tab Key Val Do (Sep a Owned)). }
split.
- refine(active_sparse_frame s t bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(alloc_body,s) C eq_refl _ _ Run).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s) C eq_refl _ _ Run).
+ intros xs ys X Y All a Owned;exact(Keep xs ys X Y All a (or_introl Owned)).
- intros a Owned;exact(Keep old fresh B T Gr a(or_intror Owned)).
Qed.
End Qz10cd.

Module Qz10ce.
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
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Theorem prior_account_from_peer_for_rows input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib cell pins lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory t a=memory s a.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder /\forall a,pinned_word tx cell pins a ->memory(state_frame t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
destruct(block_mark_from_peer_for_rows en fin bs pl rows n bo arr tx log builder addr cell pins val
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))
ltac:(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G) Low Prior Off
ltac:(change(pinned_sources(state_frame en)tx pins);rewrite Eq;exact Pin) Arg Fit
ltac:(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query) Mark)as(New & Keep).
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
assert(Pb:pinned_sources before tx pins).
{ change(pinned_sources(state_frame before)tx pins);rewrite Back;change(pinned_sources fin tx pins).
apply(pinned_sources_frame en fin tx cell pins);[change(pinned_sources(state_frame en)tx pins);rewrite Eq;exact Pin|exact(proj1(evaluate_invariants _ _ _ _ Mark))|exact Keep]. }
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof(withdrawal_group_witness_return input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb ltac:(lia) U P Gb ltac:(lia) Read Time)as Gl.
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gl|].
pose proof Gb as(hp & xs & ys & H & Al & Max & BL & TL & _).
intros a Owned;destruct(pinned_heap_interval_for_rows before bs pl rows n bo arr tx log builder hp cell pins Gb H Low Prior ltac:(lia) Off
(fun off tab I=>proj2(proj1(Pb off tab I))) a Owned)as(Old & Room).
pose proof(witness_word_kept before last a rv (path_code _ _ (proj1 M) _ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max Room Nb ltac:(lia) ltac:(lia) U P Read Time) Read)as W.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(state_frame before)a=memory en a);rewrite Back;exact(Keep a Owned).
Qed.
End Qz10ce.

Module Qz10cf.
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
Definition scoped_prior_item {F}(at_item now:state 64 F)bs pl rows n bo arr tx log builder aw:=
memaddrs at_item=memaddrs now /\gas_cell now tx 16=Word aw /\
forall hp old fresh r,List.Forall2(represents_block_row now bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row now tx)tx_rows fresh ->instance_group now hp(plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r fresh ->table_address r=aw ->forall b len a,instance_segments r b len ->contained_word b len a ->memory at_item a=memory now a.
Theorem scoped_item_key {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:
scoped_transaction_tables now bs pl rows n bo arr tx log builder ->
scoped_prior_item at_item now bs pl rows n bo arr tx log builder aw ->
has_word at_item(strlit "t")aw ->has_word at_item(strlit "ordinal")ordinal ->
evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\scoped_transaction_key_words now bs pl rows n bo arr tx log builder addr 20.
Proof.
intros G (Dom & Field & Frame) T I Run.
assert(From:forall hp old fresh,List.Forall2(represents_block_row now bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row now tx)tx_rows fresh ->instance_group now hp(plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
w2n addr+20<=dimword 64 /\forall x,query_words addr 20 x ->exists r b len,List.In r fresh /\instance_segments r b len /\contained_word b len x).
{ intros hp old fresh B Tx Gr;set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(right;left;reflexivity).
destruct(row_binding_member now tx _ fresh row Tx Member)as(xs & r & ys & Eq & (_ & Ptr) & Size & _).
change(gas_cell now tx 16=Word(table_address r))in Ptr;rewrite Field in Ptr;injection Ptr as Id.
assert(R:List.In r fresh)by(rewrite Eq;apply in_elt).
assert(In:List.In r(old++fresh))by(apply in_or_app;auto).
pose proof(group_member_source_view now hp r (proj1(proj1 Gr r In)) at_item Dom
(Frame hp old fresh r B Tx Gr R (eq_sym Id)))as Classified.
destruct(classified_item_return at_item finish (table_address r) ordinal _ _ ltac:(now rewrite <-Id) I Classified Run)as[Bad|(key & v & Match & Fit & Words)];[discriminate Bad|].
injection Match as A V;subst key;change(table_bytes r=20)in Size;rewrite Size in Fit,Words.
split;[exact Fit|intros x Q;destruct(Words x Q)as(b & len & Seg & Cell);exists r,b,len;auto]. }
split;[destruct G as(h & xs & ys & _ & _ & _ & _ & _ & _ & _ & B & Tx & _ & Gr & _);exact(proj1(From h xs ys B Tx Gr))|].
intros hp old fresh B Tx Gr;exact(proj2(From hp old fresh B Tx Gr)).
Qed.
Definition prior_transaction_item {F}(item now:state 64 F)bs pl rows n bo arr tx log builder:=
scoped_prior_item item now bs pl rows n bo arr tx log builder.
Theorem transaction_item_key {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:
active_block_transaction_tables now bs pl rows n bo arr tx log builder ->
prior_transaction_item at_item now bs pl rows n bo arr tx log builder aw ->
has_word at_item(strlit "t")aw ->has_word at_item(strlit "ordinal")ordinal ->
evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\transaction_key_words now bs pl rows n bo arr tx log builder addr 20.
Proof. exact(scoped_item_key at_item finish now bs pl rows n bo arr tx log builder aw ordinal addr value). Qed.
End Qz10cf.

Module Qz10d0.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz17b Qz17a Qz378 Qz32a Qz627 Qz628 Qz5ff Qz8f Qzde Qze3.

Import Qz54 Qz629.
Local Opaque evaluate guest_table.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).

Lemma nullary_call_frame {F} (s t : state 64 F) name body :
FLOOKUP (code s) name = Some ([],(body,One)) ->
evaluate (Call (Some (None,None)) name [],s) = (None,t) ->
exists u v,
reached (Call (Some (None,None)) name []) s body (set_locals FEMPTY (dec_clock s)) /\
evaluate (body,set_locals FEMPTY (dec_clock s)) = (Some (panSem.Return v),u) /\
state_frame t = state_frame u /\clock t=clock u.
Proof.
intros Decl Run.
assert (Lookup : lookup_code (code s) name ([] : list (panSem.v 64)) = Some (body,(FEMPTY,One))).
{ unfold lookup_code. rewrite Decl.
cbn [list.LENGTH list.ZIP List.map fst snd].
assert (Distinct : list.LIST_REL (fun (arg : varname * shape) (value : panSem.v 64) => snd arg = shape_of value) [] []) by constructor.
now rewrite (proj2 (bool_decide_spec _) Distinct). }
destruct (ordinary_call_exit _ _ _ _ _ Run Logic.I)
as (vs & p & ls & sh & v & u & Args & Found & Body & _ & ->).
change (Some [] = Some vs) in Args. injection Args as <-.
rewrite Lookup in Found. injection Found as <- <- <-.
assert (Clock : clock s <> 0%N).
{ intro Zero. rewrite evaluate_eqn in Run.
cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite Lookup, Zero in Run. discriminate. }
exists u,v. split; [|split; [exact Body|split;reflexivity]].
eapply reached_child; [apply reached_root|].
apply (called_run _ _ _ _ _ _ One). exists []. auto.
Qed.
Theorem returning_merge_stages {F}(s t:state 64 F):
code s=guest_table ->evaluate(system_incorporate_call,s)=(None,t) ->
exists build next en z val,reached system_incorporate_call s builder_incorporation_call build /\
evaluate(builder_incorporation_call,build)=(None,next) /\state_frame build=state_frame s /\
reached system_incorporate_call s merge_body en /\state_frame en=state_frame next /\
evaluate(merge_body,en)=(Some(panSem.Return val),z) /\state_frame t=state_frame z /\clock t=clock z.
Proof.
intros C Run;destruct(nullary_call_frame s t (strlit "incorporate_tx_into_block") _ ltac:(rewrite C;exact incorporated_lookup) Run)
as(fin & rv & Site & Body & End & Time).
rewrite incorporation_body_exact in Site,Body.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit builder_incorporation_call eq_refl) Body)as(next & Build & Tail).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit merge_incorporation_call eq_refl) Tail)as(last & Merge & Return).
rewrite(return_zero_state _ _ _ Return)in End,Time.
change(state_frame t=state_frame last)in End;change(clock t=clock last)in Time.
assert(At:reached system_incorporate_call s merge_incorporation_call next).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Build]|apply seq_left_run]. }
destruct(nullary_call_frame next last (strlit "merge_tx_into_block") merge_body ltac:(rewrite(path_code _ _ C _ _ At);exact merge_root_decl) Merge)
as(z & val & In & Eval & Final & Cl).
exists(set_locals FEMPTY(dec_clock s)),next,(set_locals FEMPTY(dec_clock next)),z,val.
split;[eapply reached_child;[exact Site|apply seq_left_run]|split;[exact Build|split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ At In)|split;[reflexivity|split;[exact Eval|split;congruence]]]]]].
Qed.
End Qz10d0.

Module Qz10d1.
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
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1033 Qz1038 Qz6a5 Qz8c5 Qzd6e Qz670 Qz4a Qz1c6 Qz8f Qz17c.
Import Qz1094 Qz1095 Qz1096 Qz4d Qze0 Qz41 Qz1093 Qz6fe Qz651.
Import Qz628 Qz54 Qz10d0 Qz1097 Qz10bc Qz10bb Qz5f3.
Theorem builder_account_and_storage_stages {F}(s t:state 64 F):
code s=guest_table -> evaluate(builder_incorporation_call,s)=(None,t) ->
exists b mid,reached builder_incorporation_call s (While outer_guard account_scan_body)b /\
state_frame b=state_frame s /\evaluate(While outer_guard account_scan_body,b)=(None,mid) /\
reached builder_incorporation_call s storage_outer_tail mid /\
(withdrawal_empty_outer mid ->state_frame t=state_frame mid) /\
exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\clock t=clock last.
Proof.
intros C Run.
destruct(nullary_call_frame s t (strlit "update_builder_from_tx") builder_program ltac:(rewrite C;exact builder_decl) Run)as(final & ret & At & Eval & Last & Clock).
rewrite builder_entry_shape in At,Eval;unfold builder_after_index in At,Eval.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Eval)as(ix & u & _ & A1 & R1 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 R1)as(aw & v & _ & A2 & R2 & ->).
rewrite account_scan_shape in A2,R2;unfold after_account_count in A2,R2.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 R2)as(cap & z & _ & A3 & R3 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A3 R3)as(i & last & _ & A4 & R4 & ->).
lazymatch type of R4 with evaluate(_,?st)=_=>set(b:=st)in * end.
rewrite evaluate_eqn in R4;cbn[evaluate_body]in R4;rewrite fix_clock_evaluate in R4.
destruct(evaluate(While outer_guard account_scan_body,b))as[[r|]mid]eqn:Loop in R4.
{ pose proof(byte_flow_sound (While outer_guard account_scan_body) eq_refl _ _ _ Loop)as Bad;injection R4 as -> <-;exact(False_rect _ Bad). }
assert(Here:reached builder_incorporation_call s (While outer_guard account_scan_body)b)by(eapply reached_child;[exact A4|apply seq_left_run]).
exists b,mid;split;[exact Here|split;[reflexivity|split;[exact Loop|split;[eapply reached_child;[exact A4|apply seq_right_run;exact Loop]|]]]].
split.
- intros(tx & tab & Ts & Slot & Zero);rewrite Last;change(state_frame last=state_frame mid).
exact(empty_builder_storage_frame mid last tx tab ret Ts Slot Zero R4).
- exists last,ret;exact(conj R4(conj Last Clock)).
Qed.

Theorem withdrawal_builder_account_stages {F}(s t:state 64 F):
code s=guest_table -> evaluate(builder_incorporation_call,s)=(None,t) ->
exists b mid,reached builder_incorporation_call s (While outer_guard account_scan_body)b /\
state_frame b=state_frame s /\evaluate(While outer_guard account_scan_body,b)=(None,mid) /\
reached builder_incorporation_call s storage_outer_tail mid /\
(withdrawal_empty_outer mid ->state_frame t=state_frame mid).
Proof.
intros C Run.
destruct(builder_account_and_storage_stages s t C Run)as(b & mid & Reach & Frame & Loop & Tail & Empty & _).
exists b,mid;exact(conj Reach(conj Frame(conj Loop(conj Tail Empty)))).
Qed.
End Qz10d1.

Module Qz10d2.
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
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1033 Qz1038 Qz6a5 Qz8c5 Qzd6e Qz670 Qz4a Qz1c6 Qz8f Qz17c.
Import Qz1094 Qz1095 Qz1096 Qz4d Qze0 Qz41 Qz1093 Qz6fe Qz651.
Import Qz628 Qz54 Qz10d0 Qz1097 Qz10bc Qz10bb Qz5f3.
Import Qz14b Qz64f Qz10d1 Qz64e.
Lemma account_scan_writer_calls {F} root (s:state 64 F) P:
code s=guest_table ->returning_frame_calls root s P (listed_builder_call withdrawal_account_changes) ->
returning_frame_calls root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Live). }
unfold listed_builder_call in Reader;apply existsb_exists in Reader as(name & In & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name [strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:state_frame fin=state_frame en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item);exact(pure_frame (function_body guestFn_htab_item) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_memeq);exact(comparison_preserves_frame en fin _ (path_code _ _ C _ _ Visit) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq);exact(pure_frame (function_body guestFn_u256_eq) eq_refl en fin _ (path_code _ _ C _ _ Visit) Ev).
Qed.
End Qz10d2.

Module Qz10d3.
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
Import Qz648 Qz61c Qze7 Qz5 Qz3 Qz81 Qze1 Qz318 Qz651 Qz1 Qze3 Qzd4 Qz44a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz1031 Qz67c Qz184 Qzd6e Qz8c Qz4f9.
Import Qz1032 Qz64e Qz629 Qz8f Qz4f5 Qz890.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1033 Qz1038 Qz6a5 Qz8c5 Qzd6e Qz670 Qz4a Qz1c6 Qz8f Qz17c.
Import Qz1094 Qz1095 Qz1096 Qz4d Qze0 Qz41 Qz1093 Qz6fe Qz651.
Import Qz628 Qz54 Qz10d0 Qz1097 Qz10bc Qz10bb Qz5f3.
Import Qz14b Qz64f Qz10d1 Qz64e.
Import Qz5ff Qz10d2 Qzd64 Qz103a Qz1e Qz18.
Definition withdrawal_named_transfers {F}(names:list mlstring)(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall f (vs:list(panSem.v 64)) cmd ls rt b u z val,List.In f names ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->pinned_sources u tx pins ->
active_block_transaction_tables z bs pl rows n bo arr tx log builder /\
(forall a,pinned_word tx cell pins a ->memory z a=memory u a).
Local Abbreviation withdrawal_account_transfers := (withdrawal_named_transfers withdrawal_account_changes).
End Qz10d3.

Module Qz10d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzcca Qz6ad Qz876 Qzc74 Qz32a Qz17c Qz1e Qze3 Qz81 Qze1 Qz5 Qz3.
Theorem initialized_withdrawal_key_address input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_withdrawals)sys ->
reached (function_body guestFn_process_withdrawals)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:before_cut tail_marker system_packet_site safe_before_init(function_body guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qz10d4.

Module Qz10d5.
Import Base.
Import words alignment.
Import lemmas.
Import Qz6a5 Qz6aa Qz4f Qz8f2.
Open Scope N_scope.

Definition row_allocations (r:record_table) : list N :=
let slots:=N.max 2 (2*record_half r)+1 in
[88; slots*record_stride r; slots*32; slots*8].
Definition block_allocations := List.flat_map row_allocations (block_rows++[account_index_table]).
Definition alloc_sizes := List.fold_left (fun (p:word 64) n=>heap_next p (n2w n)).
Lemma block_key_allocation_schedule bs:
block_key_address bs=alloc_sizes block_allocations (heap_next bs(n2w 80)).
Proof. reflexivity. Qed.

Definition padded_bytes := List.fold_right (fun n total=>n+7+total) 0.
Lemma heap_next_interval (p:word 64) n:
w2n p+n+7<dimword 64 ->w2n p+n<=w2n(heap_next p(n2w n))<=w2n p+n+7.
Proof.
intros Room;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change (dimword 64) with 18446744073709551616 in *;change (2^3) with 8.
rewrite !N.mod_small by lia.
pose proof(N.div_mod (w2n p+(n+7)) 8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n p+(n+7)) 8 ltac:(discriminate));lia.
Qed.
Lemma allocation_schedule_above sizes (p:word 64): w2n p+padded_bytes sizes<dimword 64 ->
w2n p<=w2n(alloc_sizes sizes p).
Proof.
revert p;induction sizes as[|n rest IH];intros p Fit;[reflexivity|].
change(w2n p+(n+7+padded_bytes rest)<dimword 64)in Fit.
destruct(heap_next_interval p n ltac:(lia))as[Lo Hi].
change(w2n p<=w2n(alloc_sizes rest (heap_next p(n2w n)))).
specialize(IH (heap_next p(n2w n)) ltac:(lia));lia.
Qed.
Lemma block_key_above_record (bs:word 64): w2n bs<=w2n heap_limit ->
w2n bs+80<=w2n(block_key_address bs).
Proof.
intros Fit;change(w2n bs<=2952790016)in Fit.
assert(Cost:padded_bytes block_allocations < 1000000)by(vm_compute;reflexivity).
rewrite block_key_allocation_schedule.
destruct(heap_next_interval bs 80 ltac:(change(dimword 64)with 18446744073709551616;lia))as[Lo Hi].
pose proof(allocation_schedule_above block_allocations (heap_next bs(n2w 80)) ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
Qed.
End Qz10d5.

Module Qz10d6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e Qz5 Qz3 Qz81 Qze1 Qz10d4 Qzcca Qzd6e Qz10d5 Qz8f2 Qzd64 Qz103a Qz10c9 Qzd4 Qz18 Qz4f Qz23 Qz2ac Qze3.
Open Scope N_scope.

Lemma withdrawal_key_at_merge {F}(s:state 64 F) bo arr idx w:
withdrawal_tables s bo arr idx w ->installed_key_address s ->
w_buf w=block_key_address(w_bs w) /\
w2n(w_bs w)+80<=w2n(block_key_address(w_bs w)) /\w2n(block_key_address(w_bs w))+64<=w2n(w_ts w).
Proof.
intros(hp & a & d & e & H & Al & Max & K & J & Cap & B & T & Low & BufEnd & LogEnd & OutEnd & ArrEnd & Before & BEnd & BtEnd & R0 & R1 & R2 & R3 & Rest) (bs & Bs & Key).
rewrite B in Bs;injection Bs as <-;rewrite K in Key;injection Key as Eq.
split;[exact Eq|split;[apply block_key_above_record;lia|rewrite <-Eq;lia]].
Qed.
End Qz10d6.

Module Qz10d7.
Import Base.
Import finite_map.
Import panSem.
Import Ast.
Import Qz1051 Qz17c Qze3 Qz81 Qz5 Qz3.
Lemma withdrawal_reached_builder_key {F}(en u:state 64 F) q:
code en=guest_table ->reached(function_body guestFn_process_withdrawals)en q u ->
FLOOKUP(globals u)builder_key=FLOOKUP(globals en)builder_key.
Proof.
intros C At;apply(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ C
(eq_refl:keeps_key builder_key after_builder_name (function_body guestFn_process_withdrawals)=true) At)).
Qed.
End Qz10d7.

Module Qz10d8.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Definition index_binding_marker(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_account")|_=>false end.
Definition scan_item_seq:=match account_scan_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition scan_item_if:=match scan_item_seq with Seq p _=>p|_=>Skip end.
Definition scan_item_yes:=match scan_item_if with If _ p _=>p|_=>Skip end.
Definition scan_item_post:=match scan_item_yes with Dec _ _ _ q=>q|_=>Skip end.
Definition scan_index_bind:=match scan_item_post with Dec _ _ _ q=>q|_=>Skip end.
Definition scan_index_route:=[binding_tail;seq_first;conditional_yes;declaration_tail;declaration_tail].
Example scan_index_route_checked:unique_route scan_index_route index_binding_marker account_scan_body scan_index_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qzef Qze3 Qz3b7 Qz327 Qz32a Qz2ac Qzbfc.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Definition account_index_header(p:prog 64):=match p with
|Dec k _ _ (Seq _ (Seq _ (DecCall _ _ f (Var Global tab::_) _)))=>
bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_accts")|_=>false end.
Example account_index_caller_checked:origins_checked account_index_header no_origin(message_named(strlit "idx_start_account")) /\
route_sites(strlit "idx_start_account")=[scan_index_bind] /\
FLOOKUP guest_table(strlit "idx_start_account")=Some([(strlit "addr",One)],(index_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Lemma scoped_account_index_caller {F} scope (initial b en:state 64 F):
excludes_site(disallowed_parent account_index_header no_origin)(fun _=>true)scope=true ->account_index_header scope=false ->code initial=guest_table ->reached Qz1e.entry_call initial scope b ->
reached scope b index_body en ->exists caller addr,
reached scope b scan_index_bind caller /\has_word caller(strlit "addr")addr /\
has_word en(strlit "addr")addr /\state_frame en=state_frame caller.
Proof.
intros Allowed Off C Root At;destruct account_index_caller_checked as((D & P) & Only & Fn).
pose proof(path_code _ _ C _ _ Root)as Cb.
destruct(reached_incoming _ _ _ D P scope b en index_body Cb Allowed Off At eq_refl)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_name(strlit "idx_start_account")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Root Site) Mark)as Member.
change(List.In site(route_sites(strlit "idx_start_account")))in Member;rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_account"=strlit "idx_start_account" /\ [Var Local(strlit "addr")]=args)in Here;destruct Here as[_ <-].
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Ptr in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ Cb _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|q v' aa vv Sh Rest];subst.
destruct(shaped_one v (eq_sym Sh))as[addr ->];exists caller,addr;exact(conj Site(conj Ptr(conj eq_refl eq_refl))).
Qed.
End Qz10d8.

Module Qz10d9.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Import Qz44a Qz10d8 Qz1052 Qz1049 Qz107b Qz627 Qze78 Qz650 Qz54 Qze3 Qz1051.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Definition miss_marker(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_pre_tx_account")|_=>false end.
Definition miss_route:=[declaration_tail;seq_second;seq_second;binding_tail;seq_second].
Example account_miss_route:unique_route miss_route miss_marker index_body(builder_read_bind false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example account_miss_scope:scope_route miss_route miss_marker index_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition index_tail:=match index_body with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition index_callees:=Eval vm_compute in call_closure 5000 [] [strlit "idx_start_account"].
Definition proper_index_child f:=negb(bool_decide(f=strlit "idx_start_account")) &&existsb(fun k=>bool_decide(k=f))index_callees.
Example index_no_recursion:forallb(excluded_entry account_index_header proper_index_child)(functions guestAst)=true /\
excludes_site account_index_header proper_index_child index_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma index_no_reentry {F}(s t:state 64 F):code s=guest_table ->reached index_body s index_body t ->t=s.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(p & u & Edge & Next)];[reflexivity|].
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s p u)in Edge;inversion Edge;subst.
lazymatch type of Next with reached _ ?st _ _=>pose proof(excluded_reach _ _ (proj1 index_no_recursion) index_tail st index_body t C (proj2 index_no_recursion) Next)as Bad;discriminate Bad end.
Qed.
Import extra.
Import Qz9d Qz682 Qz74 Qz64 Qze0 Qz629.
Import asm.
Definition index_after_tag:=match index_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition index_lookup:=match index_after_tag with Seq _ q=>q|_=>panLang.Skip end.
Definition index_after_lookup:=match index_lookup with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition index_hit:=match index_after_lookup with Seq p _=>p|_=>panLang.Skip end.
Lemma index_hit_falls {F}(s t:state 64 F):evaluate(index_hit,s)=(None,t) ->t=s.
Proof.
change index_hit with (@panLang.If 64 (Cmp NotEqual(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip).
intro Run;destruct(if_or_skip _ _ _ _ Run)as[(w & _ & _ & Yes)|No];[rewrite evaluate_eqn in Yes;cbn[evaluate_body]in Yes;destruct(eval s _);[destruct(_<=?_)|];discriminate Yes|congruence].
Qed.
Lemma reached_account_miss_frame {F}(initial s t:state 64 F)buf addr:
code initial=guest_table ->reached Qz1e.entry_call initial index_body s ->
reached index_body s(builder_read_bind false)t ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
has_word s(strlit "addr")addr ->w2n buf+64<=dimword 64 ->
has_word t(strlit "addr")addr /\unchanged_around_bytes s t(w2n buf)64.
Proof.
intros C Root At KB Addr Fit;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ account_miss_route account_miss_scope C Root At)
as(x & X & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & p4 & y4 & A4 & B4 & p5 & y5 & A5 & B5 & Id & End).
pose proof(index_no_reentry s x Cs X)as ->.
change(Some index_tail=Some p1)in A1;injection A1 as <-.
change(Some index_after_tag=Some p2)in A2;injection A2 as <-.
change(Some index_lookup=Some p3)in A3;injection A3 as <-.
change(Some index_after_lookup=Some p4)in A4;injection A4 as <-.
change(Some(builder_read_bind false)=Some p5)in A5;injection A5 as <-;subst y5.
assert(C3:code y3=guest_table)by(exact(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) B1) B2) B3))).
change(child_run(Seq index_hit(builder_read_bind false))y4 (builder_read_bind false)t)in B5;inversion B5;subst.
match goal with H:evaluate(index_hit,_)=(None,_)|-_=>apply index_hit_falls in H;subst t end.
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s index_tail y1)in B1;inversion B1;subst.
lazymatch type of B2 with child_run _ ?st _ _=>change(child_run(Seq index_tag index_after_tag)st index_after_tag y2)in B2 end;inversion B2;subst.
change(child_run(Seq (index_part(strlit "addr")8 20)index_lookup)y2 index_lookup y3)in B3;inversion B3;subst.
change(child_run(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_idx_accts");Var Local(strlit "kb")]index_after_lookup)y3 index_after_lookup y4)in B4;inversion B4;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_ && _)%bool in Look;discriminate Look.
- change(FLOOKUP(globals s)builder_key=Some val)in H5;rewrite KB in H5;injection H5 as <-.
destruct(builder_key_piece_frame (set_var(strlit "kb")(ValWord buf)s) y2 buf index_tag (or_introl eq_refl) Cs ltac:(reflexivity) Fit H2)as(L2 & W2).
assert(C2:code y2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H2);exact Cs).
assert(K2:has_word y2(strlit "kb")buf)by(unfold has_word;rewrite L2;reflexivity).
destruct(builder_key_piece_frame y2 y3 buf _ (or_intror(or_introl eq_refl)) C2 K2 Fit H3)as(L3 & W3).
destruct H9 as(vs & Args & Look & Tick);rewrite C3 in Look;lookup_merge_table_body Look (function_body guestFn_htab_get).
pose proof(get_return_frame (set_locals ls(dec_clock y3)) u val0 C3 H11)as Fr.
split.
+ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals y3)(strlit "addr")=Some(ValWord addr)).
rewrite L3,L2;exact Addr.
+ intros a Away;change(memory(state_frame u)a=memory s a);rewrite Fr;change(memory y3 a=memory s a).
exact(eq_trans(W3 a Away)(W2 a Away)).
Qed.
End Qz10d9.

Module Qz10da.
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
Import Qz1 Qz5 Qz3 Qz4a Qz54 Qz67 Qz153 Qz184 Qz150 Qz152 Qz4d Qz14a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz658.
Lemma item_result_fields {F}(s t:state 64 F)ret:
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value].
Proof.
change(evaluate(Seq(If item_guard_expr no_item Skip)item_leaf_tail,s)=(Some(panSem.Return ret),t) ->ret=empty_item \/exists key value,ret=panSem.RStruct[ValWord(n2w 1);key;value]).
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval s item_guard_expr)as[[[test]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body no_item eval extra.OPT_MMAP]in Run;injection Run as <- _;now left.
- rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
do 4(let v:=fresh "v" in let u:=fresh "u" in let R:=fresh "R" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & _ & R & ->);clear Run;rename R into Run).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in Run;rewrite !FLOOKUP_UPDATE in Run;cbn in Run.
destruct(_<=?_)in Run;[injection Run as <- _;right;do 2 eexists;reflexivity|discriminate Run].
Qed.
End Qz10da.

Module Qz10db.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Import extra.
Import list.
Import asm.
Import Qz10d8 Qz10da Qz658 Qzef Qze3.
Definition scan_guard:exp 64:=Cmp NotEqual (RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)).
Definition scan_advance:=match scan_item_seq with Seq _ q=>q|_=>panLang.Skip end.
Lemma scan_item_entry_shape:account_scan_body=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "aw");Var Local(strlit "i")]scan_item_seq.
Proof. reflexivity. Qed.
Lemma scan_item_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz81.entry_call x(strlit "htab_item")[Var Local(strlit "aw");Var Local(strlit "i")]body ls rt ->
body=item_body /\exists aw i,has_word x(strlit "aw")aw /\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C (vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "aw"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[aw ->]end.
match goal with H:snd (_,One)=shape_of i |- _=>destruct(shaped_one i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma scoped_scan_index_item_path {F} scope (initial b caller:state 64 F)addr:
scope_route scan_index_route index_binding_marker scope ->code initial=guest_table ->reached Qz1e.entry_call initial scope b ->
reached scope b scan_index_bind caller ->has_word caller(strlit "addr")addr ->
exists x en finish aw i value,reached scope b account_scan_body x /\
has_word x(strlit "aw")aw /\has_word en(strlit "t")aw /\has_word en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
state_frame en=state_frame x /\state_frame en=state_frame caller.
Proof.
intros Scope C Root Site Key;pose proof(path_code _ _ C _ _ Root)as Cb.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ scan_index_route_checked Scope C Root Site)
as(x & X & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & p4 & y4 & A4 & B4 & p5 & y5 & A5 & B5 & Id & End).
change(Some scan_item_seq=Some p1)in A1;injection A1 as <-.
change(Some scan_item_if=Some p2)in A2;injection A2 as <-.
change(Some scan_item_yes=Some p3)in A3;injection A3 as <-.
change(Some scan_item_post=Some p4)in A4;injection A4 as <-.
change(Some scan_index_bind=Some p5)in A5;injection A5 as <-;subst y5.
change(child_run(Dec(strlit "post")One(RField 2(Var Local(strlit "s")))scan_index_bind)y4 scan_index_bind caller)in B5;inversion B5;subst.
change(child_run(Dec(strlit "addr")One(RField 1(Var Local(strlit "s")))scan_item_post)y3 scan_item_post y4)in B4;inversion B4;subst.
change(child_run(If scan_guard scan_item_yes panLang.Skip)y2 scan_item_yes y3)in B3;inversion B3;subst.
lazymatch type of B2 with child_run _ ?st _ ?en=>change(child_run(Seq scan_item_if scan_advance)st scan_item_if en)in B2 end;inversion B2;subst.
rewrite scan_item_entry_shape in B1;inversion B1;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite (path_code _ _ Cb _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- destruct(scan_item_arguments x _ _ _ (path_code _ _ Cb _ _ X) H11)as(-> & aw & i & Aw & T & I).
change(Some val0=Some(ValWord addr))in Key;injection Key as ->.
destruct(item_result_fields _ _ _ H13)as[Empty|(key & value & Fields)].
+ rewrite Empty in H9;cbn[scan_guard eval set_var set_locals locals empty_item]in H9;rewrite FLOOKUP_UPDATE in H9.
injection H9 as <-;discriminate H4.
+ rewrite Fields in H7;cbn[eval set_var set_locals locals]in H7;rewrite FLOOKUP_UPDATE in H7;injection H7 as ->.
exists x,(set_locals ls(dec_clock x)),u,aw,i,value;split;[exact X|split;[exact Aw|split;[exact T|split;[exact I|split;[now rewrite <-Fields|]]]]].
split;[reflexivity|].
exact(eq_sym(read_only_observation (fun st:state 64 F=>st)(fun _=>false) ltac:(intros f Bad;discriminate Bad) item_body eq_refl (set_locals ls(dec_clock x)) u _ (path_code _ _ Cb _ _ X) H13)).
Qed.
End Qz10db.

Module Qz10dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Import Qz9d Qz10cf.
Import Qz102f Qz102d.
Lemma prior_item_after_key_write {F}(item entry now:state 64 F)bs pl rows n bo arr tx log builder aw (buf:word 64):
state_frame item=state_frame entry ->memaddrs entry=memaddrs now ->
gas_cell entry tx 16=Word aw ->w2n tx+72<=dimword 64 ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->
unchanged_around_bytes entry now(w2n buf)64 ->scoped_prior_item item now bs pl rows n bo arr tx log builder aw.
Proof.
intros Frame Dom Field Fit Lo Hi Same.
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base & size & Cover & Bl & Bh).
assert(Region:plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx base size)by(left;exact Cover).
split;[change(memaddrs(state_frame item)=memaddrs now);rewrite Frame;exact Dom|split].
- unfold gas_cell in *;rewrite Same;[exact Field|right;rewrite frame_slot_offset by lia;lia].
- intros hp old fresh r B T Gr In _ b len a Seg Bound.
assert(Member:List.In r(old++fresh))by(apply in_or_app;auto).
destruct(proj1 Gr r Member)as(_ & Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
change(memory(state_frame item)a=memory now a);rewrite Frame;change(memory entry a=memory now a);symmetry;apply Same.
unfold contained_word in Bound;unfold segment_apart in Away;lia.
Qed.
End Qz10dc.

Module Qz10dd.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Import Qz10d8 Qze78 Qz1096 Qz6fe Qz44a Qz184 Qz1032 Qz651.
Definition account_item_marker(p:prog 64):=match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_item" /\k=strlit "aw")|_=>false end.
Definition builder_family:=Eval vm_compute in call_closure 5000 [] [strlit "update_builder_from_tx"].
Definition builder_children f:=negb(bool_decide(f=strlit "update_builder_from_tx")) &&existsb(fun k=>bool_decide(k=f))builder_family.
Example aw_protected:
forallb(excluded_entry account_item_marker builder_children)(functions guestAst)=true /\
local_path_check(strlit "aw")builder_children account_scan_region=true /\account_item_marker account_scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma scan_decl_step {F}(s x:state 64 F)k sh e q:
reached(Dec k sh e q)s account_scan_body x ->exists v,eval s e=Some v /\reached q(set_var k v s)account_scan_body x.
Proof.
intros R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|inversion Edge;subst;eauto].
Qed.
Theorem captured_account_write_table {F}(b x:state 64 F)tx aw:
code b=guest_table ->FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot b tx 16 aw ->
reached builder_incorporation_call b account_scan_body x ->has_word x(strlit "aw")aw.
Proof.
intros C Ts Slot R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
change(child_run(panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[])b p u)in Edge;inversion Edge;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);change(Some []=Some vs)in Args;injection Args as <-;
unfold lookup_code in Look;rewrite C,builder_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look] end.
change(reached builder_program(set_locals FEMPTY(dec_clock b))account_scan_body x)in Tail.
rewrite builder_entry_shape in Tail;destruct(scan_decl_step _ _ _ _ _ _ Tail)as(idx & Read & Rest).
unfold builder_after_index in Rest;destruct(scan_decl_step _ _ _ _ _ _ Rest)as(v & LoadedValue & Path).
lazymatch type of LoadedValue with eval ?st _ =Some v=>change(eval st(field_load "ts" 16)=Some v)in LoadedValue;rewrite(field_load_value st "ts" tx 16 aw Ts Slot)in LoadedValue end;injection LoadedValue as <-.
destruct aw_protected as(Closed & PathOK & Mark).
unfold has_word;lazymatch type of Path with reached _ ?st _ _=>rewrite(checked_local_at_site _ _ _ _ st Closed C PathOK _ _ Path Mark);reflexivity end.
Qed.
End Qz10dd.

Module Qz10de.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz656 Qz1094 Qz628 Qz657.
Import Qze78 Qz1096 Qz6fe Qz44a Qz184 Qz1032 Qz651.
Import Qz10dd Qz10d8 Qz10db.
Local Abbreviation loop := (While outer_guard account_scan_body).
Local Abbreviation closed := (excludes_site account_item_marker builder_children).
Example account_tail_closed:closed scan_item_seq=true /\ closed storage_outer_tail=true /\ builder_children(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma account_body_child_closed {F}(s t:state 64 F)p:
code s=guest_table ->child_run account_scan_body s p t ->closed p=true.
Proof.
intros C E;rewrite scan_item_entry_shape in E;inversion E;subst.
- eapply excluded_body;[exact(proj1 aw_protected)|exact C|eassumption|exact(proj2(proj2 account_tail_closed))].
- exact(proj1 account_tail_closed).
Qed.
End Qz10de.

Module Qz10df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz8b7.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz450 Qz10cd Qz10ce Qz10cf Qz1052 Qz107b Qz8d7.
Import Qz10d9 Qz10db Qz10d8 Qz10dc Qz1c7 Qz628 Qz1094 Qz74 Qz1051.
Import Qz10dd Qz10de Qz656 Qz318 Qz44a.
Example iteration_index_scope:scope_route scan_index_route index_binding_marker account_scan_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma iteration_no_reentry {F}(x y:state 64 F):
code x=guest_table ->reached account_scan_body x account_scan_body y ->y=x.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(p & u & Edge & Tail)];[reflexivity|].
pose proof(account_body_child_closed x u p C Edge)as Closed.
pose proof(excluded_reach _ _ (proj1 aw_protected) p u account_scan_body y
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) Closed Tail)as Bad;discriminate Bad.
Qed.
Import Qz102d.
Theorem scoped_iteration_item_operand {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped initial ->reached Qz1e.entry_call initial account_scan_body b ->reached account_scan_body b index_body en ->
(forall aw,has_word b(strlit "aw")aw ->gas_cell b tx 16=Word aw) ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
reached index_body en(builder_read_bind false)u ->exists item finish aw i addr value,
has_word u(strlit "addr")addr /\scoped_prior_item item u bs pl rows n bo arr tx log builder aw /\
has_word item(strlit "t")aw /\has_word item(strlit "ordinal")i /\
evaluate(function_body guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof.
intros M Root At Write KB Lo Hi Fit Site.
destruct(scoped_account_index_caller account_scan_body initial b en eq_refl eq_refl (proj1 M) Root At)as(caller & addr & Call & In & Arg & Entry).
destruct(scoped_scan_index_item_path account_scan_body initial b caller addr iteration_index_scope (proj1 M) Root Call In)
as(x & item & finish & aw & i & value & X & Aw & T & I & Item & Orig & Exit).
pose proof(iteration_no_reentry b x (path_code _ _ (proj1 M) _ _ Root) X)as ->.
destruct(reached_account_miss_frame initial en u buf addr (proj1 M)(reached_trans _ _ _ _ _ _ Root At) Site KB Arg
ltac:(pose proof(w2n_lt tx);lia))as(Key & Keep).
assert(Slot:gas_cell en tx 16=Word aw).
{ change(gas_cell(state_frame en)tx 16=Word aw);rewrite Entry,<-Exit,Orig;exact(Write aw Aw). }
exists item,finish,aw,i,addr,value;split;[exact Key|split;[|exact(conj T(conj I Item))]].
apply(prior_item_after_key_write item en u bs pl rows n bo arr tx log builder aw buf);try assumption.
- congruence.
- symmetry;exact(reached_domain _ _ _ _ Site).
Qed.
Theorem iteration_index_item_operand {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped initial ->reached Qz1e.entry_call initial account_scan_body b ->reached account_scan_body b index_body en ->
(forall aw,has_word b(strlit "aw")aw ->gas_cell b tx 16=Word aw) ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
reached index_body en(builder_read_bind false)u ->exists item finish aw i addr value,
has_word u(strlit "addr")addr /\prior_transaction_item item u bs pl rows n bo arr tx log builder aw /\
has_word item(strlit "t")aw /\has_word item(strlit "ordinal")i /\
evaluate(function_body guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof. exact(scoped_iteration_item_operand initial b en u bs pl rows n bo arr tx log builder buf). Qed.
End Qz10df.

Module Qz10e0.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qz8b7.
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63 Qzd64.
Import Qzd5a Qzcb7.
Import Qz670.
Definition buffer_block_regions bs pl rows n log bo arr (buf:word 64):=
withdrawal_block_regions bs pl rows n log bo arr buf (buf+n2w 64)%w.
Lemma buffer_region_contained bs pl rows n log bo arr builder hp buf:
w2n (builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->
forall b len,buffer_block_regions bs pl rows n log bo arr buf b len ->
(exists base size,withdrawal_block_regions bs pl rows n log bo arr builder hp base size /\
w2n base<=w2n b /\ w2n b+len<=w2n base+size /\ 24<=len) \/
withdrawal_block_regions bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len [B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold withdrawal_block_regions;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold withdrawal_block_regions;cbn[builder_base builder_end];tauto|].
cbn[builder_base builder_end];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma compact_block_group {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr builder hp)members ->
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)members.
Proof.
intros Low End (Live & Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready & Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(buffer_region_contained bs pl rows n log bo arr builder hp buf Low End b len Own)
as[(base & size & Cover & L & R & _)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold segment_apart in *;lia.
Qed.
End Qz10e0.

Module Qz10e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102e Qz103a Qzd60 Qz6a4 Qz8c5 Qzc0c Qzc08 Qzc09 Qzc06 Qz4a Qz670 Qz10bf Qz6a5.
Import Qz103b.
Open Scope N_scope.
Definition builder_protected_segments (bs tx:word 64)(members:list table_instance) b len:=
(b=n2w 88 /\len=w2n bs+80-88) \/(b=tx /\len=72) \/
exists peer,List.In peer members /\instance_segments peer b len.
Lemma builder_snapshot_word_for_rows {F}(s:state 64 F)bs tx cell pins old fresh hp owns:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
pinned_transaction_rows pins ->pinned_sources s tx pins ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a ->
exists b len,builder_protected_segments bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group.
assert(Prefix:forall a,88<=w2n a ->w2n a+8<=w2n bs+80 ->
exists b len,builder_protected_segments bs tx(old++fresh)b len /\88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a).
{ intros a L R;exists(n2w 88),(w2n bs+80-88);split;[left;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Tx:forall a,contained_word tx 72 a ->exists b len,builder_protected_segments bs tx(old++fresh)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a).
{ intros a W;exists tx,72;split;[right;left;auto|split;[lia|split;[lia|exact(conj Fit W)]]]. }
assert(Peer:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
exists base size,builder_protected_segments bs tx(old++fresh)base size /\88<=w2n base /\24<=size /\w2n base+size<=w2n hp /\contained_word base size a).
{ intros r b len a In Seg W;destruct(proj1(proj1 Group r In))as(Base & Width & Wide & Content).
destruct(table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
exists b,len;split;[right;right;exists r;auto|auto]. }
intros a [[B|[T|(r & b & len & R & Seg & Cell)]]|[->|[->|(off & tab & Pin & Sel)]]].
- apply Prefix;unfold contained_word in B;lia.
- exact(Tx a T).
- exact(Peer r b len a R Seg Cell).
- apply Prefix;lia.
- apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Off off tab Pin)as Row.
pose proof(transaction_offset_room off Row)as Room.
destruct Sel as[->| ->].
+ apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+apply in_map_iff in Row as(spec & <- & Inside).
destruct(row_binding_member s tx _ _ spec Rows Inside)as(xs & r & ys & Seq & (_ & Field) & _).
rewrite(proj2(proj1(Pins _ _ Pin)))in Field;injection Field as Eq;subst tab.
assert(R:List.In r(old++fresh))by(apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
apply(Peer r (table_address r)88 _ R Seg);unfold contained_word.
pose proof(instance_span s hp r _ _ (proj1(proj1 Group r R))Seg);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.




Lemma separated_builder_snapshot_for_rows {F}(s:state 64 F)bs tx cell pins old fresh hp owns h r:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
pinned_transaction_rows pins ->pinned_sources s tx pins ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
w2n hp<=w2n h ->apart_from(builder_protected_segments bs tx(old++fresh))r ->
forall a,active_record_cells bs tx(old++fresh)a \/pinned_word tx cell pins a ->separated_row_word h r a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group Grow Frame a Owned.
destruct(builder_snapshot_word_for_rows s bs tx cell pins old fresh hp owns Low Prior Before Fit Off Pins Rows Group a Owned)
as(b & len & Region & L & Size & End & Cell).
exists b,len;split;[exact L|split;[exact Size|split;[lia|split;[exact(proj1(apart_as_segments _ _) Frame b len Region)|exact Cell]]]].
Qed.
End Qz10e1.

Module Qz10e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102e Qz103a Qzd60 Qz6a4 Qz8c5 Qzc0c Qzc08 Qzc09 Qzc06 Qz4a Qz670 Qz10bf Qz6a5.
Open Scope N_scope.
Import Parameters.
Import Qz8b7.
Import Qzd5a Qzcb7 Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qz5ad.
Theorem initialized_builder_index_row {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf builder_rows ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder) hp)members ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
table_bytes r=28 /\w2n builder<=w2n(table_address r) /\instance_ready s hp r /\apart_from(builder_protected_segments bs hp members)r /\
apart_from(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
set(spec:=Build_builder_table(strlit "bal_idx_accts")28 32).
destruct(builder_table_at s builder buf builder_rows spec Tables ltac:(right;left;reflexivity))
as(tab & last & Name & Lo & Bounds & Empty).
destruct(empty_row_instance s tab last (Build_record_table 0 28 32 32) ltac:(lia)
ltac:(split;[change(table_key_width 28);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Empty)
as(r & Addr & Size & Stride & Ready).
pose proof Ready as(Base & Width & Wide & Content).
assert(Span:forall b len,instance_segments r b len ->w2n tab<=w2n b /\w2n b+len<=w2n last).
{ intros b len Seg;rewrite <-Addr;exact(instance_span s last r b len Ready Seg). }
exists r;split;[rewrite Addr;exact Name|split;[exact Size|split;[rewrite Addr;lia|split]]].
- split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s s last hp _ _ _ (table_lanes r) _ Content
ltac:(lia) Width eq_refl eq_refl eq_refl _);reflexivity.
- assert(Slab:withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold withdrawal_block_regions;cbn[builder_end builder_base];tauto).
split.
+ intros b len c k Own Seg;destruct(Span c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
* left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
* right;lia.
* destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold segment_apart in *;lia.
+ intros b len c k (-> & ->) Seg;right;specialize(Span c k Seg);lia.
Qed.
End Qz10e2.

Module Qz10e3.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5d.
Import Qz10e0 Qz10e2 Qz10e1 Qzc09 Qz107e.
Import alignment.
Definition indexed_block_tables {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log buf items r,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\aligned 3 buf /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items /\List.NoDup(map table_address items) /\
(forall b len,buffer_block_regions bs pl rows n log bo arr buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs hp items)r /\apart_from(fun b len=>b=buf /\len=64)r.
Theorem prepared_indexed_block {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->installed_builder_regions s(w2n arr+128) ->
prepared_block_tables s bs pl rows n bo arr ->indexed_block_tables s bs pl rows n bo arr.
Proof.
intros Low Before (lo & key & stop & _ & _ & Align & _ & Name & _) (hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
rewrite Buf in Name;injection Name as <-.
destruct(initialized_builder_index_row s bs pl rows n log bo arr builder hp buf items Low ltac:(lia) Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
pose proof(builder_extent s builder_rows buf builder Tables)as B.
exists hp,log,buf,items,r;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Align|split;[lia|split;[exact Fit|split;[exact Bl|]]]]]]].
split;[exact(compact_block_group s bs pl rows n log bo arr builder hp buf items B Fit Gr)|split;[exact ND|split;[|exact(conj Index(conj Width(conj (N.le_trans _ _ _ Start Order)(conj Ready(conj Apart Scratch)))))]]].
intros b len Own;destruct(buffer_region_contained bs pl rows n log bo arr builder hp buf B Fit b len Own)
as[(base & size & Cover & L & R & Min)|Same];[specialize(Bounds _ _ Cover);lia|exact(Bounds _ _ Same)].
Qed.
End Qz10e3.

Module Qz10e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102e Qz103a Qzd60 Qz6a4 Qz8c5 Qzc0c Qzc08 Qzc09 Qzc06 Qz4a Qz670 Qz10bf Qz6a5.
Open Scope N_scope.
Import Parameters.
Import Qzd5a Qzcb7 Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qz5ad.
Import Qzed2.
Lemma fresh_instance_is_reusable {F}(s:state 64 F)hp r:
instance_ready s hp r ->reusable_instance_ready s hp r.
Proof.
intros(L & W & S & C);exact(conj L(conj W(conj S(fresh_contents_reusable _ _ _ _ _ _ C)))).
Qed.
Lemma bound_instance_list_unique {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->instance_ready s hp r) ->(forall r,List.In r ys ->instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(fresh_instance_is_reusable s hp r (Rx r (or_introl eq_refl)))
(fresh_instance_is_reusable s top peer (Ry peer (or_introl eq_refl))));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma record_groups_agree {F}(s:state 64 F)hp top bs tx bspec tspec old fresh xs ys owns frame:
List.Forall2(represents_block_row s bs)bspec old ->List.Forall2(represents_block_row s tx)tspec fresh ->
instance_group s hp owns(old++fresh) ->
List.Forall2(represents_block_row s bs)bspec xs ->List.Forall2(represents_block_row s tx)tspec ys ->
instance_group s top frame(xs++ys) ->old=xs /\fresh=ys.
Proof.
intros B T G B' T' G';split.
- refine(bound_instance_list_unique s hp top bs _ old xs B B' _ _);intros q In.
+ exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In)))).
+ exact(proj1(proj1 G' q (in_or_app _ _ _ (or_introl In)))).
- refine(bound_instance_list_unique s hp top tx _ fresh ys T T' _ _);intros q In.
+ exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In)))).
+ exact(proj1(proj1 G' q (in_or_app _ _ _ (or_intror In)))).
Qed.
End Qz10e4.

Module Qz10e5.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Definition builder_index_destination {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab h,reached alloc_body s setter en ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord tab) ->
heap_ptr_at en h ->exists r,table_address r=tab /\reusable_instance_ready en h r /\apart_from(builder_protected_segments bs tx(old++fresh))r.
Theorem builder_destination_alloc_sites_for_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:
code s=guest_table ->88<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
builder_index_destination s bs pl rows n bo arr tx log builder ->withdrawal_index_alloc_sites s bs pl rows n bo arr tx log builder cell pins.
Proof.
intros C Low Before Off G Pin Dest hp old fresh H Bl Tx Gr en tab At Name.
destruct G as(h & xs & ys & P & Al & Max & BFit & TFit & _).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) At eq_refl)as(next & Heap & Grow & Limit).
destruct(Dest hp old fresh H Bl Tx Gr en tab next At Name Heap)as(r & Key & Ready & Apart).
exists next,r;split;[exact Heap|split;[exact Limit|split;[exact Key|split;[exact Ready|]]]].
exact(separated_builder_snapshot_for_rows s bs tx cell pins old fresh hp _ next r Low Before BFit TFit Off Pin Tx Gr Grow Apart).
Qed.
End Qz10e5.

Module Qz10e6.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz107a Qz1052.
Import Qz107e Qz649 Qz318 Qz44a Qze1.
Definition fill_setter_call (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Example fill_routines_no_setter:
forallb(excluded_entry fill_setter_call builder_fill_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section BeforeSet.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64).
Hypothesis M:mapped start.
Definition index_before_set p:=forall(s en:state 64 F)site,reached root start p s ->
has_word s(strlit "kb")buf ->has_word s(strlit "rec")rec ->
reached p s site en ->fill_setter_call site=true ->memory en a=memory s a.
Lemma preceding_fill_step p q:
excludes_site fill_setter_call builder_fill_member p=true ->
framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->
index_norm root start a buf rec p ->index_before_set q ->index_before_set(Seq p q).
Proof.
intros No K R P Q s en site Visit KB Rec At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) No Tail)as Bad;congruence.
- lazymatch goal with Run:evaluate(p,s)=(None,_)|-_=>
rewrite <- (P _ _ (reached_child _ _ _ _ _ _ Visit (seq_left_run _ _ _)) KB Rec Run);
apply(Q mid en site (reached_child _ _ _ _ _ _ Visit Edge));[unfold has_word;rewrite(framed_sound _ _ K _ _ _ Run Logic.I);exact KB|
unfold has_word;rewrite(framed_sound _ _ R _ _ _ Run Logic.I);exact Rec|exact Tail|exact Mark] end.
Qed.
Lemma final_fill_set args e:index_before_set (Seq(Call(Some(None,None))(strlit "htab_set")args)(panLang.Return e)).
Proof.
intros s en site Visit KB Rec At Mark;pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(sub & mid & Edge & Tail)];[discriminate Mark|];inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(_ & <-)|(body & u & E & Next)];[reflexivity|];inversion E;subst.
lazymatch goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) E)) No Next)as Bad;congruence.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(p & u & E & _)];[discriminate Mark|inversion E].
Qed.
End BeforeSet.
Theorem builder_fill_to_setter {F} storage root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
w2n a+8<=w2n rec ->w2n rec+index_width storage<=dimword 64 ->index_before_set root start a buf rec(index_fields storage).
Proof.
intros M Fit Away Old Room;destruct storage;cbn[index_width]in Room;
cbn[index_fields allocated_index_fields function_body guestFn_idx_start_account guestFn_idx_start_storage body].
all: repeat first[apply final_fill_set;exact M|apply preceding_fill_step;[exact M|reflexivity|reflexivity|reflexivity| |]|
apply index_norm_seq;[reflexivity|reflexivity| |]|apply index_norm_if|
solve[apply(index_norm_apart_key root start a buf rec _ M Fit Away);unfold index_key_piece;auto 6]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 0);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 8);lia]|
solve[eapply(index_norm_store root start a buf rec _ M Old Room 16);lia]].
all:intros st t At K R Run.
all:first[exact(index_record_zero st t rec a (path_code _ _ (proj1 M) _ _ At) R Room Old Run)|
eapply(index_record_copy st t rec _ a (path_code _ _ (proj1 M) _ _ At) R Room Old);exact Run].
Qed.
End Qz10e6.

Module Qz10e7.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qze3 Qz159 Qz50 Qz67.
Import Qz150 Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz74 Qz1049 Qz42 Qza1 Qz17b Qze8d.
Import Qz104a Qz471 Qz679 Qz2ac.
Import Qz104b Qz1051 Qz629 Qz488.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz107a Qz1052.
Import Qz107e Qz649 Qz318 Qz44a.
Import Qz10e6 Qz31e Qz31f Qze1.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Theorem builder_allocation_setter_older_words {F}storage(s en:state 64 F)hp buf:
let allocation:=index_record_alloc storage in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached allocation s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof.
intros allocation M Hp Max KB Fit At a Old Away;pose proof(proj1 M)as C.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
assert(Mark:fill_setter_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
change(memory caller a=memory s a).
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(sub & y & E & Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) E)as Visit.
change(child_run(DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage))s sub y)in E;inversion E;subst.
- lazymatch goal with H:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(excluded_reach _ _ fill_routines_no_setter _ _ _ _ (path_code _ _ C _ _ Visit) No Next)as Bad;congruence.
- lazymatch goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Ebody Els Eshape;rewrite <-Ebody,<-Els in *|discriminate Look].
lazymatch goal with Run:evaluate(?p,?st)=(Some(panSem.Return ?v),?mid)|-_ =>
destruct(heap_alloc_return st mid (n2w(index_width storage)) v (eq_trans eq_refl C) eq_refl Run)as(base & Ptr & Grow & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Grow Max).
assert(Width:w2n(n2w(index_width storage):word 64)=index_width storage)by(destruct storage;reflexivity).
rewrite Width in Grow.
lazymatch type of Next with reached _ ?st _ _=>
transitivity(memory st a);[refine(builder_fill_to_setter storage allocation s a buf hp M Fit Away Old ltac:(pose proof(w2n_lt heap_limit);lia)
st caller site Visit _ (bind_same _ _ _) Next Mark);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact KB|
change(memory u a=memory s a);rewrite Mem;reflexivity] end.
Qed.


Theorem allocation_setter_older_words {F}(s en:state 64 F)hp buf:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached alloc_body s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof. exact(builder_allocation_setter_older_words false s en hp buf). Qed.
End Qz10e7.

Module Qz10e8.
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
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Import Qz10e5 Qz10e7 Qze99 Qze98 Qze50 Qz1c7 Qz670 Qz17c.
Definition incoming_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\reusable_instance_ready s hp r /\
apart_from(builder_protected_segments bs tx(old++fresh))r /\
apart_from(fun b len=>b=buf /\len=64)r.
Example fill_preserves_builder_index:
forallb(Qz17c.entry_ok (builder_index_name false) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name false) builder_fill_member alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem incoming_index_destination {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped s ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
incoming_builder_index s bs pl rows n bo arr tx log builder buf ->
builder_index_destination s bs pl rows n bo arr tx log builder.
Proof.
intros M KB Fit G Layout hp old fresh H Bl Tx Gr en tab h At Name Heap.
destruct G as(h0 & xs & ys & P & Al & Max & _);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(Layout hp old fresh H Bl Tx Gr)as(r & Global & Ready & Apart & Scratch).
rewrite(proj2(reached_keeps_key _ _ (proj1 fill_preserves_builder_index) _ _ _ _ (proj1 M)(proj2 fill_preserves_builder_index) At)),Global in Name;injection Name as <-.
exists r;split;[reflexivity|split;[|exact Apart]].
destruct(observed_output_floor table_set_entry_observer alloc_body s en setter (w2n hp)
setter_floor_checked (proj1 M) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) At eq_refl)as(next & P & Grow & Limit).
unfold heap_ptr_at in P;rewrite Heap in P;injection P as <-.
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow Width eq_refl
(reached_domain _ _ _ _ At)(reached_byte_order _ _ _ _ At) _).
intros b len a Seg Cell;destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b len Seg)as(L & Size & End).
pose proof(Scratch buf 64 b len (conj eq_refl eq_refl) Seg)as Away.
apply(allocation_setter_older_words s en hp buf M H Max KB Fit At a);unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End Qz10e8.

Module Qz10e9.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qz8b7.
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63 Qzd64.
Import Qzd5a Qzcb7.
Import Qz670 Qze78 Qz10e3 Qz10e4 Qz10e8 Qz10e1 Qz10e0 Qze50 Qz107e.
Definition active_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r.
Lemma active_index_before_allocation {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:
active_builder_index s bs pl rows n bo arr tx log region buf ->incoming_builder_index s bs pl rows n bo arr tx log region buf.
Proof.
intros Active hp old fresh H Bl Tx Gr;destruct(Active hp old fresh H Bl Tx Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
exists r;exact(conj Name(conj(fresh_instance_is_reusable s hp r Ready)(conj Apart Scratch))).
Qed.
Definition fresh_index_names:=Eval vm_compute in call_closure 5000 [] [strlit "state_fresh_tx"].
Definition fresh_index_routines f:=existsb(fun k=>bool_decide(k=f))fresh_index_names.
Example fresh_keeps_index_global:
forallb(Qz17c.entry_ok (builder_index_name false) fresh_index_routines)(functions guestAst)=true /\
keeps_key (builder_index_name false) fresh_index_routines Qz8c7.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz10e9.

Module Qz10ea.
Import Qz8b7.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Lemma index_older_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
active_builder_index en bs pl rows n bo arr tx log builder buf ->active_builder_index last bs pl rows n bo arr tx log builder buf.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qz10ea.

Module Qz10eb.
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
Import alignment.
Import Qzddb Qzd5b.
Definition active_record_cells (bs tx:word 64)(members:list table_instance)(x:word 64):=
contained_word bs 80 x \/contained_word tx 72 x \/exists r b len,List.In r members /\instance_segments r b len /\contained_word b len x.
Import Qz10e4.
Lemma sparse_frame_row_lists {F}(en last:state 64 F)bs tx hp next owns old fresh xs ys:
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n hp<=w2n next ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->instance_group en hp owns(old++fresh) ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->
List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row last tx)tx_rows ys ->instance_group last next owns(xs++ys) ->
old=xs /\fresh=ys.
Proof.
intros BsFit TxFit Grow Block Tx Gr Dom Byte Old Bo Tf Full.
refine(record_groups_agree last next next bs tx _ _ old fresh xs ys owns owns _ _ _ Bo Tf Full).
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
- apply(group_data_frame en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qz10eb.

Module Qz10ec.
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
Import alignment.
Import Qzddb Qzd5b.
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Import Qz10e9 Qz10eb Qz107e.
Import Qzdef Qz8f2 Qzc01 Qz9d Qzdf0.
Theorem storage_key_index_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
pose proof(Qzdef.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz10ec.

Module Qz10ed.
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
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05 Qz675 Qz693.
Import alignment.
Import Qz676 Qz16b Qz158 Qz6a5 Qz672 Qz189 Qz184.
Import Qzc06.
Import Qzc07 Qzc08 Qzed2 Qz10e4 Qz515 Qz671.
Theorem setter_array_origin {F}(s t:state 64 F)hp top r q owns key value ret:
instance_ready s hp r ->instance_ready t top q ->table_address q=table_address r ->apart_from owns r ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall a,query_words key(table_bytes r)a ->exists b n,owns b n /\contained_word b n a) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & Shape) Final Address Away Bounds Query Fit H Al Hi M T K V Run.
set(tab:=table_address r)in *;set(a:=table_arrays_at r)in *;set(size:=table_bytes r)in *;set(stride:=table_stride r)in *.
pose proof(proj1(apart_as_segments _ _)Away)as Sep.
destruct Shape as[(Lay & Head & Empty)|(pos & next & Ready & Range & Twice)].
- destruct(empty_table_set_ready s t tab (n2w 1) size stride (array_keys a)(array_nodes a)(array_order a)(n2w 0)(array_capacity a)(Word value) ret M T V Empty Head ltac:(change(1<=2*array_half a);lia) ltac:(change(0<2*array_half a);lia) Lay Run)as(G & Live).
assert(R:instance_ready t hp r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply singleton_ready_routed;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a /\2=2*1);lia]. }
left;exact(reusable_address_unique t top hp q r (fresh_instance_is_reusable t top q Final)(fresh_instance_is_reusable t hp r R) Address).
- set(P:=fun ks ns ord cap=>separated_segments owns tab stride ks ns ord cap /\((ks=array_keys a /\ns=array_nodes a /\ord=array_order a /\cap=array_capacity a) \/w2n hp<=w2n ks)).
assert(Entry:owned_heap_table s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[split;[exact Sep|left;repeat split;reflexivity]|].
exact(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(insert_owned_heap_table s t tab hp key (Word value) ret size stride (table_lanes r) P Entry
ltac:(intros ks ns ord cap sn so [Old Origin] N O;split;[intros b n B;destruct(Old b n B)as(Head & _);specialize(Bounds b n B);split;[exact Head|split;[left;lia|split;left;lia]]|right;lia]) H Al Hi Base W eq_refl
ltac:(intros ks ns ord cap p nx Rd [S Origin];pose proof Rd as(((_ & _ & _ & _ & Small & _) & _) & _);
apply resident_from_separation;[unfold table_key_width in W;lia|exact Small|exact Fit|intros x X;destruct(Query x X)as(b & n & B & L & U);specialize(Bounds b n B);lia|];
intros x X;destruct(Query x X)as(b & n & B & Cell);destruct(S b n B)as(A1 & A2 & A3 & A4);unfold table_regions;
pose proof(contained_outside _ _ _ _ _ Cell A1);pose proof(contained_outside _ _ _ _ _ Cell A2);pose proof(contained_outside _ _ _ _ _ Cell A3);pose proof(contained_outside _ _ _ _ _ Cell A4);tauto)
M T K V Run)as(stop & Ptr & Align & Room & ks & ns & ord & half & p & nx & (S & Origin) & Rd & Count & Twice' & Min' & Ak' & An' & Ao' & End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:instance_ready t stop(replace_arrays r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
pose proof(reusable_address_unique t top stop q (replace_arrays r new)(fresh_instance_is_reusable t top q Final)(fresh_instance_is_reusable t stop _ R) Address)as ->.
destruct Origin as[(-> & -> & -> & Cap)|Fresh];[left|right;exact Fresh].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity.
Qed.
End Qz10ed.

Module Qz10ee.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Import Qz10ed.
Theorem group_member_array_origin {F}(s t:state 64 F)hp stop owns pre r post a key value ret:
instance_group s hp owns(pre++r::post) ->List.NoDup(map table_address(pre++r::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns(pre++post)b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
instance_group t stop owns(pre++replace_arrays r a::post) ->
replace_arrays r a=r \/w2n hp<=w2n(array_keys a).
Proof.
intros Group Unique Bounds Query Fit H Al High M T K V Run Final.
assert(In:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
assert(After:List.In(replace_arrays r a)(pre++replace_arrays r a::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r In)as(Ready & Sep).
refine(setter_array_origin s t hp stop r (replace_arrays r a)(other_segments owns(pre++post)) key value ret Ready (proj1(proj1 Final _ After)) eq_refl _ _ Query Fit H Al High M T K V Run).
- intros b n c k [O|(q & Q & S)] C;[exact(Sep b n c k O C)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
refine(proj2 Group r q In Q' _ b n c k S C).
intro Eq;rewrite map_app in Unique;cbn [map]in Unique;pose proof(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address r) Unique)as N;apply N;rewrite <-map_app,Eq;apply in_map;exact Q.
- intros b n [O|(q & Q & S)];[exact(Bounds b n O)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
destruct(proj1(proj1 Group q Q'))as(Base & Width & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live Base Wide b n S).
Qed.
End Qz10ee.

Module Qz10ef.
Import Qz8b7.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qz10ee Qz10e4.
Theorem framed_owned_record_set_origin {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret extra:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\
instance_group t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n top) /\
(forall b len x,owns b len \/extra b len ->contained_word b len x ->memory t x=memory s x) /\
forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
(forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\table_address q=table_address r /\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->table_address r<>tab ->List.In r(old++fresh)).
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Extra Sep Run.
set(regions:=fun b len=>owns b len \/extra b len).
assert(Full:instance_group s hp regions(old++fresh)).
{ split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy & Away);split;[exact Rdy|].
intros base len c k [O|E] Seg;[exact(Away base len c k O Seg)|exact(Sep hp old fresh H Block Tx Group item In base len c k E Seg)]. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|E];[exact(Bounds b len O)|exact(Extra hp H b len E)]. }
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. specialize(Query hp old fresh Block Tx Group);rewrite ListEq in Unique,Full,Query.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp regions pre item post key value ret Full Unique RegionBounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & [O|[E|(q & InQ & Diff & Seg)]] & C);exists b,len;split;try exact C;
[left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
pose proof(group_member_array_origin s t hp stop regions pre item post a key value ret Full Unique RegionBounds
ltac:(rewrite Size;intros cell Q;destruct(Query cell Q)as(b & len & [O|[E|(q & InQ & Diff & Seg)]] & C);exists b,len;split;try exact C;
[left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run Kept)as Origin.
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;left;assumption|assumption]).

pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[lia|split]]].
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[rewrite <-NewList;exact Kept|split].
* intros h Y;unfold heap_ptr_at in Y;rewrite H in Y;injection Y as <-;lia.
* split;[intros b len x In Cell;exact(Keep b len x (or_introl In) Cell)|].
intros h xs ys Hp B Y Gr;unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Group B Y Gr)as(<- & <-).
split.
-- intros q Q;rewrite <-NewList in Q;rewrite ListEq;apply in_app_or in Q as[L|[<-|R]].
++ exists q;split;[apply in_or_app;left;exact L|auto].
++ exists item;split;[apply in_or_app;right;left;reflexivity|split;[reflexivity|exact Origin]].
++ exists q;split;[apply in_or_app;right;right;exact R|auto].
-- intros r In NotDestination;rewrite <-NewList;rewrite ListEq in In;apply in_app_or in In as[L|[<-|R]].
++ apply in_or_app;left;exact L.
++ congruence.
++ apply in_or_app;right;right;exact R.
Qed.

Theorem framed_peer_record_set_origin {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret extra:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\
instance_group t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n top) /\
(forall b len x,owns b len \/extra b len ->contained_word b len x ->memory t x=memory s x) /\
forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
(forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\table_address q=table_address r /\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->table_address r<>tab ->List.In r(old++fresh)).
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
eapply(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
G Member Slot M T K V Fit);[|exact Extra|exact Sep|exact Run].
intros hp old fresh Bl Tx Gr a Q;destruct(Query hp old fresh Bl Tx Gr a Q)as(b & len & [O|Peer] & W).
- exists b,len;exact(conj(or_introl O)W).
- exists b,len;exact(conj(or_intror(or_intror Peer))W).
Qed.

Theorem framed_peer_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret extra:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from extra item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\
instance_group t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n top) /\
forall b len x,owns b len \/extra b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
destruct(framed_peer_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit Query Extra Sep Run)
as(stop & os & fs & P & Al & Hi & Bl & Tx & Group & Grow & Keep & Origin).
exists stop,os,fs;exact(conj P(conj Al(conj Hi(conj Bl(conj Tx(conj Group(conj Grow Keep))))))).
Qed.
End Qz10ef.

Module Qz10f0.
Import Qz8b7.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qz10e9 Qz10ef Qz10e4 Qz10e8 Qz107e.
Theorem index_across_peer_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,instance_segments r b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in P;rewrite H in P;injection P as <-;destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from(instance_segments r)item).
{ intros h xs ys P B' Y' Gr' item In;destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
apply apart_instances;intros b len c k Seg Sr;exact(Apart b len c k (or_intror(or_intror(ex_intro _ item(conj In Seg)))) Sr). }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
destruct(framed_peer_record_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret (instance_segments r)
Orig Member Slot M T K V Fit Query Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep).
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run);exact Name.
- split;[exact Width|split;[exact Order|split]].
+ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom _ _).
* assumption.
* intros b len x Seg Cell;exact(Keep b len x (or_intror Seg) Cell).
+ split;[|exact Scratch];intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
* exact(Apart b len c k (or_introl Pfx) Seg).
* exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
* destruct(proj2(proj1 Full q In)c k b len (or_intror Seg) Sq);unfold segment_apart;auto.
Qed.

Theorem index_across_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
refine(index_across_peer_record_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf G Member Slot M T K V Fit _ Index Run).
intros hp old fresh B Y Gr a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;auto.
Qed.
End Qz10f0.

Module Qz10f1.
Import Qz8b7.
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
Import Qz8de.
Import lemmas.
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
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdef Qz8f2.
Import alignment.
Import Qz10f0 Qz10e9.
Lemma mark_indexed_code_key {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros M G Index addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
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
assert(Ie:active_builder_index en bs pl rows n bo arr tx log builder keybuf)by(change(active_builder_index(state_frame en)bs pl rows n bo arr tx log builder keybuf);rewrite Entry;exact Index).
change(active_builder_index(state_frame t)bs pl rows n bo arr tx log builder keybuf);rewrite Exit.
exact(index_across_record_set en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) Covered Ie Body).
Qed.
End Qz10f1.

Module Qz10f2.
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
Import Qz10e9 Qz10ea Qz10ec Qz10f1 Qzdf1.
Lemma index_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros G Index Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(index_older_frame s t bs pl rows n bo arr tx log builder hp hp keybuf);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Theorem indexed_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret keybuf:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->w2n buf+64<=w2n arr+128 ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf M G Index Early Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(index_same_data s t bs pl rows n bo arr tx log builder keybuf G Index Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(index_same_data s en bs pl rows n bo arr tx log builder keybuf G Index Before De Be)as Ie.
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
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0;
pose proof(storage_key_index_frame entry z bs pl rows n bo arr tx log builder keybuf Lo Floor Early Ge0 Ie Gz (proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & _).
pose proof(mark_indexed_code_key u mid bs pl rows n bo arr tx log builder keybuf Mu Gz0 Iz ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as Im.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(index_same_data mid t bs pl rows n bo arr tx log builder keybuf Gm Im All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qz10f2.

Module Qz10f3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e Qz5 Qz3 Qz81 Qze1 Qz10d4 Qzcca Qzd6e Qz10d5 Qz8f2 Qzd64 Qz103a Qz10c9 Qzd4 Qz18 Qz4f Qz23 Qz2ac Qze3.
Open Scope N_scope.

Import Classical.
Import Qz10d3 Qz10d6 Qzdf1 Qz10bc Qz10bb Qz629 Qz5ff.
Import Qz628 Qzd64 Qz103a.


Import Qz10f2 Qz10e9.
Theorem indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u z val buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_withdrawals)body ->
reached (function_body guestFn_process_withdrawals)body system_incorporate_call en ->withdrawal_tables en bo arr idx w ->
88<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->map fst pins=[24;32;48] ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b (function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->pinned_sources u(w_ts w)pins ->active_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder /\active_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a).
Proof.
intros D start Root ToMerge W Low High Offsets Build FromBuild Run Group Pin Index.
pose proof(reached_trans _ _ _ _ _ _ Build FromBuild)as Site.
pose proof(reached_trans _ _ _ _ _ _ ToMerge Site)as At.
assert(M:mapped u)by(refine(path_mapped _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root At));split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root ToMerge))as(Id & Lo & Hi).
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root At)as(bs & Bs & Key).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & B & _);rewrite B in Bs;injection Bs as <-.
split;[exact(active_code_return u z _ pl rows n bo arr _ _ builder val M Group Key Lo Hi Run)|].
split;[|refine(active_withdrawal_code_words u z _ pl rows n bo arr _ _ builder cell pins val M Group Key Lo Hi Low High Offsets _ Run);intros off tab I;exact(proj2(proj1(Pin off tab I)))].
refine(indexed_code_return u z _ pl rows n bo arr _ _ builder val buf M Group Index _ Key Lo Hi Run).
pose proof W as(hp & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _);rewrite <-Id;lia.
Qed.
End Qz10f3.

Module Qz10f4.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Theorem new_builder_list_layout {F}(s t:state 64 F)l width cap frame rv:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
(forall a,cells frame a ->w2n a+8<=w2n l) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord l /\w2n l+24<=w2n data /\heap_ptr_at t hp /\w2n data+cap*width<=w2n hp<=w2n heap_limit /\
builder_list_layout t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(heap_list_vector_storage s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold has_word in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=heap_next l(n2w 24)) in *;set(hp:=heap_next data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End Qz10f4.

Module Qz10f5.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Definition separated_builder_list {F}(s:state 64 F)out l data used slots width:=
vector_words s l data used slots /\used<=slots /\0<slots /\0<width /\w2n l+24<=w2n data /\
separate_from_output out l 24 /\separate_from_output out data (slots*width).





Theorem builder_list_birth {F}(s t:state 64 F)l width cap rv:
code s=guest_table ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\heap_ptr_at t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->separated_builder_list t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(heap_list_vector_storage s t l rv C Hp Limit Run)as(w & k & A & B & Stop & Room & -> & Header & Words).
unfold has_word in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as <-;injection B as <-.
set(data:=heap_next l(n2w 24)) in *;set(stop:=heap_next data((n2w width*n2w cap)%w))in *.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold separate_from_output;rewrite N.mul_comm;intuition lia.
Qed.
End Qz10f5.

Module Qz10f6.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Definition builder_header(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off [0;8;16] /\a=(l+n2w off)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same (D & Nn & K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition published_builder_list(ad:word 64)off l data count cap:=
separating_conjunction(word_points_to(ad+n2w off)%w(panSem.Word l))(builder_header l data count cap).
Theorem publish_builder_list {F}(s t:state 64 F)out ad off l data count cap width:
has_word s(strlit "ad")ad ->has_word s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->
separated_builder_list s out l data count cap width ->
evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->
holds(published_builder_list ad off l data count cap)(memory t) /\separated_builder_list t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words & Rest).
destruct(stored_word s t _ (Var Local(strlit "l")) _ l (increment_eval s _ _ (n2w off) A) L Put)as(_ & Field & Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_ & _ & _ & _ & Below & _);
destruct Member as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:vector_words t l data count cap).
{ destruct Words as(D & Nn & K);unfold vector_words,gas_cell;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i & Member & Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem carried_builder_list {F}(s t:state 64 F)out ad off l data count cap width:
holds(published_builder_list ad off l data count cap)(memory s) ->separated_builder_list s out l data count cap width ->
(forall a,cells(published_builder_list ad off l data count cap)a ->memory t a=memory s a) ->
gas_cell t ad off=panSem.Word l /\separated_builder_list t out l data count cap width.
Proof.
intros Owned (_ & Rest) Frame;destruct(holds_local _ _ _ Frame Owned)as(_ & Field & Words);exact(conj Field(conj Words Rest)).
Qed.
End Qz10f6.

Module Qz10f7.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import alignment.
Import Parameters.
Import Qz631 Qz6a5 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Definition builder_table_store off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma local_builder_table_store {F}(s t:state 64 F)ad tab stop off:
has_word s(strlit "ad")ad -> has_word s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->created_table s tab stop 32 32 ->
evaluate(builder_table_store off,s)=(None,t) ->
stored_record_table t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below (Hp & Al & Bounds & Layout) Run.
destruct(stored_word s t _ (Var Local(strlit "t")) _ tab (increment_eval s _ _ (n2w off) A) T Run)as(D & Field & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(store_keeps_bindings _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(empty_header_transport s t stop stop tab 32 32 no_segments Layout (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition builder_table_args:list(exp 64):=constructor_operands 32 4.
Lemma builder_table_call {F}(s t:state 64 F)tab b ls sh rv:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
Qz81.entry_call s(strlit "htab_new")builder_table_args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
rv=ValWord tab /\exists stop,created_table t tab stop 32 32 /\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al (vs & A & Look & Tick) Run.
cbn [builder_table_args constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(returned_record_constructor entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Run)as(-> & stop & New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(fresh_table_keeps_cell entry t tab _ a M H High Bound Run)]].
Qed.
End Qz10f7.

Module Qz10f8.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import alignment.
Import Parameters.
Import Qz631 Qz6a5 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa Qzbfc.
Definition builder_table_stage {F}(s t:state 64 F)off ad tab stop:=
mapped t /\heap_ptr_at t stop /\aligned 3 stop /\has_word t(strlit "ad")ad /\w2n tab+88<=w2n stop<=w2n heap_limit /\
stored_record_table t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma stored_builder_table_stage {F}(s writer t:state 64 F)off ad tab stop:
mapped writer ->has_word writer(strlit "ad")ad ->has_word writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->
created_table writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->
evaluate(builder_table_store off,writer)=(None,t) ->builder_table_stage s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H & Al & Size & _).
destruct(local_builder_table_store writer t ad tab stop off A T Small Old New Put)as(Owned & G & L & Keep).
split;[exact(mapped_preserved _ writer _ _ Put M)|split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact Al|split;[unfold has_word;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition bound_table_then off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")builder_table_args(Seq(builder_table_store off)p).
Definition assigned_table_then off p:prog 64:=Seq(local_table_constructor 32 4)(Seq(builder_table_store off)p).
Lemma table_stage_frame_tail {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(bound_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(bound_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_table_then off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz81.entry_call s(strlit "htab_new")builder_table_args b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_table_call s z tab b ls rt val M H Low High Al Entry Get)as(-> & stop & New & Prior).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:has_word writer(strlit "t")tab)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[exact(stored_builder_table_stage s writer u off ad tab stop (mapped_preserved _ _ _ _ Get M) Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.


Lemma assigned_table_stage_tail {F}(s t:state 64 F)off p ad tab ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->has_word s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(assigned_table_then off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(assigned_table_then off p)s p u /\builder_table_stage s u off ad tab stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(returning_sequence (local_table_constructor 32 4)_ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_table_store off)p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(record_constructor_call s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity) Call)as(T & (stop & New) & Prior).
destruct(returning_local_call s mid (Some(strlit "t")) _ _ Call)as(b & ls & sh & v & fin & Entry & E & Frame & Loc).
assert(Am:has_word mid(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(stored_builder_table_stage s mid u off ad tab stop (mapped_preserved _ _ _ _ Call M) Am T Small Old New Prior Put)|exact Tail]].
Qed.
End Qz10f8.

Module Qz10f9.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Definition builder_list_args width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma builder_list_call {F}(s t:state 64 F)width cap b ls sh l rv:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->0<width ->0<cap ->width*cap<dimword 64 ->
Qz81.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l /\heap_ptr_at t stop /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->separated_builder_list t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit (vs & A & Look & Tick) Run;pose proof(proj1 M)as C.
cbn [builder_list_args extra.OPT_MMAP eval]in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_list_birth entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data & stop & -> & End & Below & Span & New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(fresh_list_keeps_cell entry t l _ a M Hp Limit Low Run).
Qed.
Definition builder_field_store off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem assigned_builder_field {F}(s u t:state 64 F)width cap off l ad:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap),s)=(None,u) ->
evaluate(builder_field_store off,u)=(None,t) ->
exists data stop,heap_ptr_at t stop /\has_word t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(published_builder_list ad off l data 0 cap)(memory t) /\separated_builder_list t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(returning_local_call s u (Some(strlit "l")) _ _ Make)as(b & ls & sh & rv & z & Entry & Run & Same & Loc).
destruct(builder_list_call s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data & stop & -> & End & Below & Span & Old & New).
assert(L:has_word u(strlit "l")l)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(store_keeps_bindings _ _ _ _ Put)as(LocT & GT).
assert(Ht:heap_ptr_at t stop).
{ unfold heap_ptr_at;rewrite GT;change(heap_ptr_at(state_frame u)stop);rewrite Same;exact End. }
assert(At:has_word t(strlit "ad")ad)by(unfold has_word;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word u t _ (Var Local(strlit "l")) _ l (increment_eval u _ _ (n2w off) A) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(publish_builder_list u t out ad off l data 0 cap width A L Small Before _ Put).
change(separated_builder_list(state_frame u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End Qz10f9.

Module Qz10fa.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import Qz10f9 Qz5fa Qzbfc.
Definition builder_field_result {F}(s t:state 64 F)width cap off l ad data stop:=
mapped t /\heap_ptr_at t stop /\has_word t(strlit "ad")ad /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(published_builder_list ad off l data 0 cap)(memory t) /\separated_builder_list t out l data 0 cap width.
Definition assigned_field_then width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap))(Seq(builder_field_store off)p).
Definition bound_field_then width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(builder_list_args width cap)(Seq(builder_field_store off)p).
Lemma assigned_field_tail {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(assigned_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(assigned_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(returning_sequence (Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(builder_list_args width cap)) _ _ _ _ eq_refl Run)as(mid & Call & Rest).
destruct(returning_sequence (builder_field_store off) p _ _ _ eq_refl Rest)as(u & Put & Tail).
destruct(assigned_builder_field s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data & stop & Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(mapped_preserved _ mid _ _ Put (mapped_preserved _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma fields_frame_tail {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(bound_field_then width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(bound_field_then width cap off p)s p u /\builder_field_result s u width cap off l ad data stop /\evaluate(p,u)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(returning_binding_consumes_clock _ _ _ _ _ s t ret Run)as Tick.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (bound_field_then width cap off p)s) Run)as(vs & b & ls & rt & val & z & fin & Args & Look & Enter & Get & At & Body & EndMem & _).
assert(Entry:Qz81.entry_call s(strlit "lst_new")(builder_list_args width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(builder_list_call s z width cap b ls rt l val M H High W K Fit Entry Get)as(data & stop & -> & End & Below & Span & Older & New).
destruct(returning_sequence (builder_field_store off)p _ _ _ eq_refl Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Aw:has_word writer(strlit "ad")ad)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:has_word writer(strlit "l")l)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & G).
assert(Hp:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite G;exact End).
assert(Au:has_word u(strlit "ad")ad)by(unfold has_word;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(mapped_preserved _ writer _ _ Put (mapped_preserved _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(stored_word writer u _ (Var Local(strlit "l")) _ l (increment_eval writer _ _ (n2w off) Aw) L Put)as(_ & _ & Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(publish_builder_list writer u out ad off l data 0 cap width Aw L Small Old (New out Order) Put).
Qed.
End Qz10fa.

Module Qz10fb.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import Qz10f9 Qz8b8.
Import Qze3 Qze1 Qz10fa Qze6.
Definition ensure_publish:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition ensure_new_lists:=bound_field_then 40 4 16 (assigned_field_then 16 4 24 (assigned_field_then 24 2 32 ensure_publish)).


Definition installed_builder_list {F}(s:state 64 F)out ad off l data cap width:=
holds(published_builder_list ad off l data 0 cap)(memory s) /\separated_builder_list s out l data 0 cap width.
Lemma keep_previous_builder_field {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:
builder_field_result s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->
w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->
installed_builder_list s out ad oldoff oldlist olddata cap width ->installed_builder_list t out ad oldoff oldlist olddata cap width.
Proof.
intros(_ & _ & _ & Below & Span & Older & _) NewOff OldOff Diff Order Low (Owned & Layout).
assert(Frame:forall a,cells(published_builder_list ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a [->|(j & In & ->)];apply Older.
- rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(carried_builder_list s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem ensure_list_frame_publication {F}(s t:state 64 F)ad l ret:
mapped s ->heap_ptr_at s l ->w2n l<=w2n heap_limit ->has_word s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(ensure_new_lists,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) nonce code balance_data nonce_data code_data stop,
reached ensure_new_lists s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\
w2n l+24<=w2n balance_data /\w2n balance_data+160<=w2n nonce /\
w2n nonce+24<=w2n nonce_data /\w2n nonce_data+64<=w2n code /\
w2n code+24<=w2n code_data /\w2n code_data+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
installed_builder_list caller out ad 16 l balance_data 4 40 /\
installed_builder_list caller out ad 24 nonce nonce_data 4 16 /\installed_builder_list caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(fields_frame_tail s t 40 4 16 _ l ad ret M H High A Old ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run)as(u & fin & bd & nonce & P1 & First & Rest & Mem).
pose proof First as(Mu & Hu & Au & Hd1 & Span1 & _);change(w2n bd+160<=w2n nonce<=w2n heap_limit)in Span1.
destruct(assigned_field_tail u fin 16 4 24 _ nonce ad ret Mu Hu (proj2 Span1) Au ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Rest)as(v & nd & code & P2 & Second & More).
pose proof Second as(Mv & Hv & Av & Hd2 & Span2 & _);change(w2n nd+64<=w2n code<=w2n heap_limit)in Span2.
destruct(assigned_field_tail v fin 24 2 32 ensure_publish code ad ret Mv Hv (proj2 Span2) Av ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(dimword 64)with 18446744073709551616;lia) More)as(caller & cd & stop & P3 & Third & Last).
pose proof Third as(Mc & Hc & Ac & Hd3 & Span3 & _);change(w2n cd+48<=w2n stop<=w2n heap_limit)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_ & _ & _ & _ & _ & F1 & _);destruct Second as(_ & _ & _ & _ & _ & F2 & _);destruct Third as(_ & _ & _ & _ & _ & F3 & _).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_ & _ & _ & _ & _ & _ & B);pose proof Second as(_ & _ & _ & _ & _ & _ & Nn);pose proof Third as(_ & _ & _ & _ & _ & _ & C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:installed_builder_list v out ad 16 l bd 4 40)by(eapply keep_previous_builder_field;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply keep_previous_builder_field;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End Qz10fb.

Module Qz10fc.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz103d Qzf0 Qz73 Qz1c.
Import Qz103e Qz42 Qz54 Qz14b Qz26.
Import Qz1045 Qz1046 Qz8c Qzd4 Qz1d0 Qz710 Qz378 Qz1044 Qz18 Qz4f Qz150 Qz159 Qz50 Qz67.
Import Qz1048 Qzbfc Qz173 Qz81 Qze1.
Import Qz679 Qze3 Qz3b5 Qz12b.
Definition record_factory f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition builder_record_function f:=record_factory f \/f=strlit "htab_set".


Definition first_record_value (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition ensure_allocate:=match first_record_value(function_body guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition ensure_fields:=first_record_value ensure_allocate.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) b ls rt en u val,builder_record_function f ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.














End Fields.
End Qz10fc.

Module Qz10fd.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import alignment.
Import Parameters.
Import Qz631 Qz6a5 Qz6a4 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fb Qz10fc.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Definition builder_table_layout {F}(s:state 64 F)tab bound size stride:=empty_owned_table s bound tab size stride no_segments \/
owned_heap_table s bound tab size stride (fun _ _ _ _=>True).
End Qz10fd.

Module Qz10fe.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import alignment.
Import Parameters.
Import Qz631 Qz6a5 Qz6a4 Qz676 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qze3 Qz10f8 Qz10fb Qz10fc.
Lemma carry_empty_builder_table {F}(s t:state 64 F)ad tab stop next off (writes:list N):
mapped s ->mapped t ->stored_record_table s ad tab stop(Build_record_table off 32 32 4) ->
off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes ->
(forall j,List.In j writes ->j+8<=40) ->
(forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->
stored_record_table t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt ((Domain & Field) & Bounds & Table) Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold gas_cell;cbn [record_offset];rewrite Stable;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(empty_header_transport s t stop next tab 32 32 no_segments Table Grow Dom).
intros i I;unfold gas_cell;rewrite Stable;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:ensure_fields=bound_table_then 0(assigned_table_then 8 ensure_new_lists).
Proof. reflexivity. Qed.
Definition fresh_builder_account {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=
stored_record_table s ad tab1 stop(Build_record_table 0 32 32 4) /\stored_record_table s ad tab2 stop(Build_record_table 8 32 32 4) /\
installed_builder_list s out ad 16 l1 d1 4 40 /\installed_builder_list s out ad 24 l2 d2 4 16 /\installed_builder_list s out ad 32 l3 d3 2 24.
Theorem ensure_account_publish_frame {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem).
destruct(assigned_table_stage_tail u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2).
destruct(ensure_list_frame_publication v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qz10fe.

Module Qz10ff.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz95a Qz67 Qz18 Qz159 Qz4f Qz156 Qz9d Qzfd Qz4a Qz8f Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c Qzd4.
Import Qzfe7 Qz10f6 Qz81 Qz679 Qz54.
Import alignment.
Import Parameters.
Import Qz631 Qz6a5 Qz6a4 Qz184 Qz156 Qz4a.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fb Qz10fc.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Definition builder_accounts_layout {F}(s:state 64 F)tab bound:=empty_owned_table s bound tab 20 24 no_segments \/
owned_heap_table s bound tab 20 24 (fun _ _ _ _=>True).


Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite <-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_ |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) end.
Qed.
End Qz10ff.
