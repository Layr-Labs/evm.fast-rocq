From Candidate Require Import ProofBatch0044 ProofBatch0045 ProofBatch0038 ProofBatch0048 ProofBatch0002 ProofBatch0049 ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0011 ProofBatch0029 ProofBatch0024 ProofBatch0039 ProofBatch0028 ProofBatch0025 ProofBatch0040 ProofBatch0043 ProofBatch0036 ProofBatch0010 ProofBatch0022 ProofBatch0021 ProofBatch0001 ProofBatch0034 ProofBatch0012 ProofBatch0006 ProofBatch0003 ProofBatch0042 ProofBatch0027 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0014 ProofBatch0023 ProofBatch0053 ProofBatch0054 ProofBatch0060 ProofBatch0059 ProofBatch0061 ProofBatch0062 ProofBatch0073 ProofBatch0072 ProofBatch0057 ProofBatch0056 ProofBatch0070 ProofBatch0065 ProofBatch0066 ProofBatch0067 ProofBatch0055 ProofBatch0069 ProofBatch0058 ProofBatch0037 ProofBatch0041 ProofBatch0009 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0032 ProofBatch0035 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.

Module Qz1780.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Theorem index_separation_memory_frame {F}(s t:state 64 F)msg hp (top:word 64) index warm:
index_message_separation s msg ->heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n hp<=w2n top ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) ->
(forall b k a,instance_segments index b k ->contained_word b k a ->memory t a=memory s a) ->
(forall r,List.In r warm ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->
index_message_separation t msg.
Proof.
intros S Ptr Limit Grow Name Nt Ready Bound Live Dom Byte Msg Ix W.
refine(index_separation_after_relocation s t msg hp top index index warm S Ptr Limit Name Ready (eq_trans Nt Name) _ eq_refl (or_introl eq_refl) Bound _ Live _).
- destruct Ready as(L & Fit & Wide & Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Old Grow Fit eq_refl Dom Byte Ix).
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Msg)|exact Bound].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Live r I)as(L & Fit & Wide & Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Old Grow Fit eq_refl Dom Byte(W r I)).
Qed.
End Qz1780.

Module Qz1781.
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
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz15b2 Qz15b6 Qz15b7 Qz1189 Qz1094.
Import Qz15b8 Qz15b9 Qz140e.
Import Qz170b Qz1780 Qz16af Qz16ac Qz116c Qz107e Qz15ba Qz17c Qz10e3 Qz15bc Qz1395 Qz116d.
Theorem scan_vector_index_separation {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf pivot dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
registered_scan_tables u bs pl rows n bo arr tx log buf pivot dir floor packet bytes msg fence first owns ->index_message_separation u msg ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
index_message_separation z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Init Stable Rx Capture Retained.
pose proof(proj1 Init)as Tables.
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
assert(Operand:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & Width & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Tables Retained h r Ptr Row Field Width)as(top & Now & Slot);exists r,top;auto.
}
destruct Init as(_ & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Tables as(h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones Tr G Sep Operand)as Addr.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(lia) Addr)
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(R:forall q,List.In q ws ->reusable_instance_ready u hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_memory_frame u z msg hp top index ws Stable H ltac:(lia)(proj1 Grow) Name (run_keeps_key _ _ vector_index_closed (cmd,u) Code Key _ _ Run) Ready Warm R Dom Byte _ _ _).
- intros a C;exact(Keep msg 176 a(proj1 Heat)C).
- intros p k a Seg C;exact(Keep p k a(Safe p k Seg)C).
- intros r I p k a Seg C;exact(Keep p k a(catalog_bound_warm_rows u hp parts records zones msg Heat ws Warm R r I p k Seg)C).
Qed.
End Qz1781.

Module Qz1782.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Import Qz170b.
Lemma index_separation_same_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->index_message_separation s msg ->index_message_separation t msg.
Proof.
intros Frame S hp ix H N R b k Seg.
assert(To:forall h r,instance_ready t h r ->instance_ready s h r).
{ intros h r (L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame t s h h _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl _ _ _);
[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))]. }
assert(B:heap_ptr_at s hp)by(change(heap_ptr_at(state_frame s)hp);rewrite <-Frame;exact H).
assert(G:FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)))by(change(FLOOKUP(globals(state_frame s))(builder_index_name false)=Some(ValWord(table_address ix)));rewrite <-Frame;exact N).
destruct(S hp ix B G (To _ _ R) b k Seg)as(M & A);split;[exact M|].
intros warm r p len Bind I (L & W & Wide & Live) Piece.
apply(A warm r p len);[|exact I| |exact Piece].
- change(List.Forall2(represents_block_row(state_frame s)msg)message_access_rows warm);rewrite <-Frame;exact Bind.
- split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame t s hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl _ _ _);
[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))].
Qed.
End Qz1782.

Module Qz1783.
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
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz15bc.

Definition registered_scan_with {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 ->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg) /\extra hp parts records zones).
Lemma registered_scan_with_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 18(split;[assumption|]);exact IX.
Qed.
End Qz1783.

Module Qz1784.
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
Theorem reserved_tables_across_layout_frame {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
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
End Qz1784.

Module Qz1785.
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
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz1783.
Definition read_covered_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (X:word 64->N->Prop):=
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>forall b len,directory_read_piece s hp dir parts records zones b len ->X b len:Prop).
Lemma cover_current_directory {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (X:word 64->N->Prop) hp:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
heap_ptr_at s hp ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->X b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(T & h & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & Heat & IX) Ptr Cover.
unfold heap_ptr_at in A,Ptr;rewrite Ptr in A;injection A as <-.
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat(Cover _ _ _ B))|exact IX].
Qed.

Theorem registered_scan_keeps_read_cover {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp top (owns X:word 64->N->Prop):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X.
Proof.
intros M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX) H Stop Al Span Cover IxCover G Dom Byte Keep.
destruct Heat0 as(Packet & Heat).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg ((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] W;apply Read;unfold lookup_layout_cell;tauto. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a Word;exact(Keep b k a (DirCover b k Piece)Word). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg) Word). }
assert(HeatT:catalog_warm_rows t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
- split;[exact(conj Packet HeatT)|].
intros b len Piece;apply DirCover;apply(directory_read_piece_origin s t hp top dir parts parts records zones Dir);[|exact Piece].
intros b0 k Q a C;exact(Keep b0 k a (DirCover b0 k Q) C).
Qed.
End Qz1785.

Module Qz1786.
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
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz6a5 Qz15b8 Qz1780 Qz170b.
Theorem scan_descriptor_owned_frame {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->covers_runtime_lookup s bs tx msg owns X ->
(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->scan_table_descriptor_words s t tx.
Proof.
intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & Block & Rows & Warm & Group & _) Cover Keep.
assert(Read:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Block Rows Warm Group a C)as(b & n & O & W);exact(Keep b n a O W). }
split;[unfold gas_cell;apply Read;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(gas_cell s tx 16=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold gas_cell;apply Read;right;right;right;exists q,(table_address q),88;split;[exact Member|split;[exact Seg|]].
assert(off+8<=88)by(cbn in I;lia);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem registered_separation_owned_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp (top:word 64) X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->heap_ptr_at s hp ->w2n hp<=w2n top ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->index_message_separation t msg.
Proof.
intros owns (Rt & h & parts & records & zones & old & fresh & index & Ph & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Rest) S H Grow Nt Dom Byte Cover Ix Keep.
destruct Rt as(h0 & os & fs & ws & P0 & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & More).
unfold heap_ptr_at in H,Ph,P0;rewrite H in Ph,P0;injection Ph as <-;injection P0 as <-.
assert(Read:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Br Trow Warm Gr a C)as(b & k & O & W);exact(Keep b k a O W). }
refine(index_separation_memory_frame s t msg hp top index ws S H ltac:(lia) Grow Name Nt Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a W;apply Read;right;right;left;exact W.
- intros b k a Seg W;apply(Keep b k a(Ix index Name Ready b k Seg)W).
- intros r I b k a Seg W;apply Read;right;right;right;exists r,b,k;exact(conj(in_or_app _ _ _ (or_intror I))(conj Seg W)).
Qed.
End Qz1786.

Module Qz1787.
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

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Local Abbreviation setter := (function_body guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key union_member)(functions guestAst) &&
keeps_key key union_member setter)[strlit "bs";strlit "ts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma block_set_names {F}(s t:state 64 F)rv: mapped s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
forall key,List.In key [strlit "bs";strlit "ts";builder_index_name false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros M Run key I;pose proof((proj1(forallb_forall _ _))block_set_keeps_records key I)as B;apply Bool.andb_true_iff in B as[E K];exact(run_keeps_key _ _ E (_,s)(proj1 M)K _ _ Run). Qed.
Definition block_set_query {F}(s:state 64 F) tx br owns key:=owned_query (record_key_size br) owns key \/
exists tr src,List.In tr tx_rows /\record_key_size br=record_key_size tr /\gas_cell s tx(record_offset tr)=Word src /\indexed_row_key s src key.

Lemma block_query_at_row {F}(s:state 64 F) hp tx br owns key small peers dst fresh:
block_set_query s tx br small key ->table_bytes dst=record_key_size br ->
(forall b len,small b len ->owns b len) ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r fresh ->List.In r peers /\reusable_instance_ready s hp r) ->
owned_query (table_bytes dst)(other_segments owns peers)key.
Proof.
intros [(Fit & Q)|(tr & src & Tin & Sz & Slot & Key)] Width Cover Rows Member.
- rewrite Width;split;[exact Fit|intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(Cover b len R))C)].
- destruct(row_binding_member s tx _ _ tr Rows Tin)as(pre & r & post & Eq & ((_ & S) & Size & _)).
destruct(Member r ltac:(rewrite Eq;apply in_elt))as(Peer & Ready).
rewrite Slot in S;injection S as EqSrc;subst src.
exact(indexed_peer_query s hp owns peers dst r key Ready Peer ltac:(congruence) Key).
Qed.
Theorem bound_block_query_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) br dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros BsO TxO FenceO M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin D Operand ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\reusable_instance_ready s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(block_query_at_row s hp tx br owns key owns (pre++tail) target fresh Operand Dw (fun _ _ H=>H) Tx FreshPeer)as(Fit & Q).
destruct(mixed_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,(pre++replace_arrays target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++replace_arrays target arrays::post)++fresh)++warm=pre++replace_arrays target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.


Theorem bound_block_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros owns M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(bound_block_query_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- right;exists tr,src;auto.
Qed.
End Qz1787.

Module Qz1788.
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
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz16ac.
Theorem catalog_warm_rows_after_peer_set {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
catalog_directory s hp dir parts records zones ->directory_growth hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->catalog_warm_rows s hp parts records zones msg ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) ->
(forall warm,List.Forall2(represents_block_row s msg)message_access_rows warm ->(forall r,List.In r warm ->reusable_instance_ready s hp r) ->forall r,List.In r warm ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
catalog_warm_rows t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte (Msg & warm & Bind & Items) Fields Keep.
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base & W & Wide & Live) & Sep);split.
+ split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte (Keep warm Bind (fun q J=>proj1(Items q J)) r I)).
+ intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Qz1788.

Module Qz1789.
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
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qz16b0 Qz16a Qz15b8 Qzdef Qzdf7 Qz6ad Qz15b7.
Lemma scan_descriptor_scratch_frame {F}(s t:state 64 F)bs tx msg fence first owns p len:
runtime_tables_owning s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
scan_table_descriptor_words s t tx.
Proof.
intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & _ & Rows & _ & Group & _) Own Size Low Write.
split;[unfold gas_cell;apply Write;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(gas_cell s tx 16=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold gas_cell;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End Qz1789.

Module Qz178a.
Import Base.
Import panSem.
Import Qzd4 Qz184 Qzc0c Qzed2 Qze97 Qzc08 Qz6a5 Qz159 Qz8c5.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros [<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem runtime_transaction_rows_apart {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec peer chosen other:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->List.In spec tx_rows ->List.In peer tx_rows ->spec<>peer ->
gas_cell s tx(record_offset spec)=Word(table_address chosen) ->reusable_instance_ready s hp chosen ->
gas_cell s tx(record_offset peer)=Word(table_address other) ->reusable_instance_ready s hp other ->
apart_from(instance_segments other)chosen.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & Unique & _)
Heap Member Peer Distinct Field Ready Cell Row.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall tag row i r,List.nth_error fresh i=Some row ->
represents_block_row s tx tag row ->reusable_instance_ready s hp r ->
gas_cell s tx(record_offset tag)=Word(table_address r) ->row=r /\List.In row members).
{ intros tag row i r At ((_ & Bound) & _ & _) Good WordAt.
assert(InRow:List.In row members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At. }
split;[|exact InRow].
apply(reusable_address_unique s hp hp row r (proj1(proj1 Group row InRow))Good).
rewrite WordAt in Bound;now injection Bound. }
destruct(row_at_index _ _ _ spec Tx Member)as(i & selected & AtSpec & AtSel & Binding).
destruct(row_at_index _ _ _ peer Tx Peer)as(j & kept & AtPeer & AtKept & Other).
destruct(Chosen spec selected i chosen AtSel Binding Ready Field)as(-> & InSel).
destruct(Chosen peer kept j other AtKept Other Row Cell)as(-> & InOther).
apply(proj2 Group chosen other InSel InOther);intro Equal.
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique;apply NoDup_app_remove_l in Unique.
assert(AtChosen:List.nth_error(map table_address fresh)i=Some(table_address chosen)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtOther:List.nth_error(map table_address fresh)j=Some(table_address other)).
{ rewrite List.nth_error_map,AtKept;reflexivity. }
assert(InRange:(i<length(map table_address fresh))%nat).
{ apply List.nth_error_Some;rewrite AtChosen;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)Unique i j InRange);congruence).
subst j;rewrite AtSpec in AtPeer;injection AtPeer as ->;contradiction.
Qed.
End Qz178a.

Module Qz178b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.
Theorem block_set_keeps_warm_rows {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->List.In spec(block_rows++[account_index_table]) ->
gas_cell s bs(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(row_binding_member s bs _ _ spec Block Member)as(pre & target & post & Old & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s h hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address pre)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(L & Size & Hi).
exact(reusable_set_segment s t hp target key value ret (proj1(proj1 Gr target U)) Ptr Max M T K V Run b len a L Size Hi
(proj1(apart_as_segments _ _)(proj2 Gr target r U R Ne) b len Seg) Cell).
Qed.
End Qz178b.

Module Qz178c.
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
Import Qz177f Qz15bc.
Theorem registered_block_query_set_mode (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_block_query_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime & Protected).
pose proof(block_set_keeps_warm_rows s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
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
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers /\reusable_instance_ready s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(block_query_at_row s hp tx br extended key owns peers item fresh Operand Dsize (fun b len H=>or_introl H) Tx FreshPeer)as(Fit & Query).
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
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
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(updated_row_bindings t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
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
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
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
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.

Theorem registered_block_query_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. apply (registered_block_query_set_mode true). Qed.


Theorem registered_indexed_block_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(registered_block_query_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns (fun _ _ H=>H) M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End Qz178c.

Module Qz178d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz102c Qzd5f Qz6aa.
Theorem block_set_scan_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
List.In spec(block_rows++[account_index_table]) ->gas_cell s bs(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros base owns InSpec Field T K V M Tables Run.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct(row_binding_member s bs _ _ spec Old InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(reusable_set_segment s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(apart_as_segments _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(gas_cell s tx 16=Word(table_address r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:table_address q<>table_address r).
{ intro E;rewrite Eq in Unique;repeat rewrite <-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fs++ws))(table_address q)Unique).
rewrite <-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:instance_segments r (table_address r)88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold gas_cell;eapply(reusable_set_segment s t hp q key val rv Ready H Max M T K V Run (table_address r)88 _ Low Len Hi (proj1(apart_as_segments _ _)Apart _ _ Seg)).
unfold contained_word;assert(off+8<=88)by(cbn in InOff;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz178d.

Module Qz178e.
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
Import Qz178d Qz15b8.
Definition index_scan_word (owns:word 64->N->Prop)(lo:N)(bs arr buf a:word 64):=
lo<=w2n a /\88<=w2n a /\(w2n a+8<=w2n bs \/w2n a+8<=w2n arr+128) /\
(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) /\exists b k,owns b k /\contained_word b k a.
Definition index_scan_observations {F}(s t:state 64 F)tx (wanted:word 64->Prop):=
scan_table_descriptor_words s t tx /\forall a,wanted a ->memory t a=memory s a.
Lemma scan_observations_same_frame {F}(s t:state 64 F)tx wanted:
state_frame t=state_frame s ->index_scan_observations s t tx wanted.
Proof.
intros E;split;[split|];[exact(f_equal(fun z=>gas_cell z tx 16)E)|intros q _ off _;exact(f_equal(fun z=>gas_cell z q off)E)|intros a _;exact(f_equal(fun z=>memory z a)E)].
Qed.
Lemma scan_observations_trans {F}(s u t:state 64 F)tx wanted:
index_scan_observations s u tx wanted ->index_scan_observations u t tx wanted ->index_scan_observations s t tx wanted.
Proof.
intros((A & B) & W)((C & D) & V);split;[split|];[exact(eq_trans C A)|intros q Q off I;exact(eq_trans(D q(eq_trans A Q)off I)(B q Q off I))|intros a I;exact(eq_trans(V a I)(W a I))].
Qed.
End Qz178e.

Module Qz178f.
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
Theorem storage_allocation_runtime {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->has_word s(strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
evaluate(alloc_body,s)=(Some(panSem.Return ret),t) ->
index_live_at hp buf X t /\runtime_tables_owning t bs tx msg fence first region /\owns_kept X s t.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run.
assert(Entry:index_live_at hp buf X s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Live)))).
destruct(live_alloc initial alloc_body s hp buf X M Base Root Bounds Away Buf End Align Low s t ret(reached_root _ _)K Entry Run)
as(Final & Words).
split;[exact Final|split;[|exact Words]].
destruct Final as(top & P & A & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
refine(reserved_tables_across_layout_frame s t bs tx msg fence first hp top region Tables H P A Grow
(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init)(alloc_body,s)C(proj1 storage_alloc_globals)_ _ Run)
(run_keeps_key _ _ (proj1 message_transaction_pointer)(alloc_body,s)C(proj2 storage_alloc_globals)_ _ Run) D B _).
intros old fresh warm Bl Tr Wa Group a Cell;destruct(Cover hp old fresh warm H Bl Tr Wa Group a Cell)as(b & n & O & W);exact(Words b n a O W).
Qed.
End Qz178f.

Module Qz1790.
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
Example storage_allocation_frame_keys:
forallb(fun k=>forallb(Qz17c.entry_ok k builder_fill_member)(functions guestAst) &&keeps_key k builder_fill_member alloc_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1790.

Module Qz1791.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
End Qz1791.

Module Qz1792.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz11bc Qz4d Qz11bb Qz11b8 Qz11ae Qzc08.
End Qz1792.

Module Qz1793.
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
Import Qz378 Qz1090 Qz61c Qz1790.
Import Qz119d Qz11b3 Qz11ae Qz85d Qz158 Qz582 Qzd87 Qze9a Qz662 Qz1105 Qz1045.
Import Qz1048 Qz1085.
Theorem storage_upsert_physical_frame {F}(s t:state 64 F)hp R out l idx frame ret:
storage_regions_inv s hp R out ->R l 24 ->mapped s ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return ret),t) ->
upsert_cell_result s t 40 frame ret.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit) Rl M L I W Apart Run.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as(Vec & Used & Slots & Width & Before & Header & Buffer).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(Lb & Lw & Lh);destruct(Below data(slots*40)Rd)as(Db & Dw & Dh).
apply(builder_upsert_slot s t l data hp used slots 40 frame idx ret M H Limit L W I);[|exact Run].
split;[exact Vec|split;[exact Used|split;[exact Slots|split;[lia|split;[lia|]]]]].
intros a Cell;destruct(Apart a Cell)as(Old & Diff);split;[exact Old|split;[exact(Diff data(slots*40)Rd)|]].
intros off In ->;pose proof(Diff l 24 Rl)as D;assert(off<=16)by(cbn in In;lia).
rewrite frame_slot_offset in D by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1793.

Module Qz1794.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz11bc Qz4d Qz11bb Qz11b8 Qz11ae Qzc08.
Import Qz108f Qz108e Qz378 Qz1048 Qz318 Qz61c Qz629 Qz64 Qz682 Qz1085 Qz1067 Qzfe7 Qz184.


Local Definition tail_names:=Eval vm_compute in grow_preparation 16(map strlit["htab_get";"lst_new";"htab_set";"lst_upsert_idx"]).
End Qz1794.

Module Qz1795.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz11bc Qz4d Qz11bb Qz11b8 Qz11ae Qzc08.
Import Qz108f Qz108e Qz378 Qz1048 Qz318 Qz61c Qz629 Qz64 Qz682 Qz1085 Qz1067 Qzfe7 Qz184.
Import Qz600 Qz3ad Qz3ac Qz333 Qz5bf Qz632 Qz1793 Qz1794 Qz119d Qzefe Qz114a Qze97 Qz1045 Qz143a.
Local Definition new_list_entry(p:prog 64):=match p with
|DecCall l One f [Const w] _=>bool_decide(l=strlit "l" /\f=strlit "alloc" /\w=n2w 24)
|_=>false end.
Local Example tail_floor_checks: output_tail_floor_check after_ensure=true /\
forallb(excluded_entry new_list_entry Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1795.

Module Qz1796.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1791 Qz1792 Qz1795 Qz114b Qz1105 Qz114a Qz1101 Qz378 Qz11b8 Qzc08 Qz17c.
Definition directory_read_assertion {F}(s:state 64 F)(hp tab:word 64)(parts:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):heap_assertion.
Proof.
set(read:=fun a=>exists b n,directory_read_piece s hp tab parts records zones b n /\contained_word b n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=memory s a|}.
intros m m' Keep Earlier a In;exact(eq_trans(Keep a In)(Earlier a In)).
Defined.
End Qz1796.

Module Qz1797.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.
Import Qz11b3.
Open Scope N_scope.
Theorem storage_new_list_above {F} X(s0 s t:state 64 F) rows heap R out rv:
xgroup_inv X s0 s heap rows R out ->mapped s ->88<=w2n heap ->
has_word s(strlit "esz")(n2w 40) ->has_word s(strlit "cap")(n2w 2) ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,w2n heap+24<=w2n data /\rv=ValWord heap /\w2n heap<=w2n hp /\xgroup_inv X s0 t hp rows(new_list_regions R heap data)out /\
new_list_regions R heap data heap 24 /\(forall b len,R b len ->new_list_regions R heap data b len).
Proof.
intros(State & Below & Data & Disj & Formed & Ro & Hp & Al & Limit) M Floor Esz Cap Run.
destruct(xgroup_state_new_list X s0 s t rows heap R out rv State Below Data M Hp Limit Floor Esz Cap Run)
as(data & hp & -> & Ht & Bnd & State' & Below' & Data' & Rh & Head & Al').
destruct(builder_list_birth s t heap 40 2(ValWord heap)(proj1 M)Hp Limit Esz Cap ltac:(lia) ltac:(lia)
ltac:(change(80<18446744073709551616);lia)Run)as(data2 & stop2 & _ & _ & _ & _ & New).
destruct(Below out 96 Ro)as(_ & _ & O3).
pose proof(w2n_lt heap_limit)as HL;change(dimword 64)with 18446744073709551616 in HL.
exists data,hp;split;[exact Head|];split;[reflexivity|split;[lia|split;[|split;[exact Rh|intros b len H;left;exact H]]]].
split;[exact State'|split;[exact Below'|split;[exact Data'|split;[exact(new_list_disjoint R heap data Disj Below Head)|]]]].
split;[|split;[left;exact Ro|split;[exact Ht|split;[exact Al'|lia]]]].
intros l[Rl|[(-> & _)|(_ & Bad)]];[|exists data2,0,2;apply New;right;lia|lia].
destruct(Formed l Rl)as(d & u & c & Sl);exists d,u,c.
destruct(Below l 24 Rl)as(_ & _ & L3).
apply(sep_list_kept s t out l d u c ltac:(change(dimword 64)with 18446744073709551616;lia));[|exact Sl].
intros off In;apply(fresh_list_keeps_cell s t heap(Some(panSem.Return(ValWord heap)))_ M Hp Limit);[rewrite header_cells_word by hcw In;cbn in In;lia|exact Run].
Qed.
End Qz1797.

Module Qz1798.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.
Import Qz11b3 Qz11b1 Qz66e Qz1797 Qzefe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_miss_physical {F} X(s0 s u:state 64 F) rows rec0 r heap R out key base len:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->(forall c k,instance_segments r c k ->segment_apart base len c k) ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,(forall a,contained_word base len a ->memory u a=memory s a) /\(forall b k,R1 b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Low Width End Diff Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(storage_new_list_above X s0 en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(FirstKeep:forall a,contained_word base len a ->memory w a=memory s a).
{ intros a C;destruct(proj2 Ie)as(_ & _ & _ & _ & _ & P & _ & Hi).
exact(fresh_list_keeps_cell en1 u4 heap _ a Me P Hi ltac:(unfold contained_word in C;lia) Body). }
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(xgroup_inv_insert_resident X s0 en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split.
- intros a C;transitivity(memory w a);[|exact(FirstKeep a C)].
destruct(proj2 Ie2)as(_ & _ & _ & _ & _ & P & _ & Hi).
destruct(proj1(proj1(proj1 Ie2)) rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
apply(reusable_set_segment en2 z hp r key heap v (proj1 Ready) P Hi Me2 eq_refl eq_refl eq_refl Body2 base len a Low Width ltac:(lia));[|exact C].
apply(proj1(apart_as_segments(fun c k=>c=base /\k=len)r));[intros c k x n [-> ->] In;exact(Diff x n In)|auto].
- split;[intros b k [Old|[[-> _]|[-> _]]];auto;right;lia|].
split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
+ apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
+ exact Lw.
+ exact Ow.
Qed.
End Qz1798.

Module Qz1799.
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
Import Qz108e Qz119d Qz1793 Qz11b3.
Theorem storage_upsert_payload_physical {F}(s t:state 64 F) hp R out l idx frame payload ret:
storage_regions_inv s hp R out ->R l 24 ->mapped s ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall a,cells frame a ->w2n a+8<=w2n hp /\forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
evaluate(storage_upsert,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Inv Part M L I Value Ty Apart Run a Own.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & body & ls & rt & slot & z & fin & Args & Look & Enter & Push & Post & Write & End & _).
change(extra.OPT_MMAP(eval s)[loc "l";Const(n2w 40);loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,I in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Push with evaluate(_,?u)=_=>set(en:=u)in * end.
assert(Ie:storage_regions_inv en hp R out)by exact Inv.
destruct(storage_upsert_physical_frame en z hp R out l idx frame slot Ie Part M eq_refl eq_refl eq_refl Apart Push)as(ptr & -> & Fit & Keeps).
destruct(Keeps a Own)as(Away & Prior).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory fin a).
transitivity(memory z a);[|exact Prior].
eapply(store_u256_entry _ fin ptr (strlit "new_value") payload ret (bind_same _ _ _) _ Ty Fit Write a Away).
Unshelve. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz1799.

Module Qz179a.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.
Import Qz11b3 Qz11b1 Qz66e Qz1798 Qz1799 Qz11bb Qz108e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_lookup_physical_word {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret base len a:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32 ->
88<=w2n base ->24<=len ->w2n base+len<=w2n heap ->contained_word base len a ->
(forall c k,instance_segments r c k ->segment_apart base len c k) ->(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I V Shp Rel Low Width End Cell Diff Apart Run.
assert(Old:w2n a+8<=w2n heap)by(unfold contained_word in Cell;lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0062.Qz11ac.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
- (* missing row *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(storage_miss_physical X s0 s2 u3 rows rec0 r heap R out key base len I2 H0 M2 T2 K2 Rel Low Width End Diff Choice)
as(stop1 & R1 & r1 & Kept & Fresh & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
transitivity(memory u3 a).
+ refine(storage_upsert_payload_physical u3 u2 stop1 R1 out heap idx (word_points_to a(memory s a)) nv ret (proj2 I3) Rh M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros x E;change(x=a)in E;subst x;split;[lia|intros b k B;destruct(Fresh b k B)as[P|P];[exact(Apart b k P)|left;lia]].
+ rewrite(Kept a Cell);exact(f_equal(fun st=>memory st a)F2).

- (* existing row: l := m.1 *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
assert(Same:memory s3 a=memory s a)by exact(f_equal(fun st=>memory st a)F2).
transitivity(memory s3 a);[|exact Same].
refine(storage_upsert_payload_physical s3 u2 heap R out x idx (word_points_to a(memory s a)) nv ret (proj2 I3) Rx M3 Lu3 Iu3 Vu3 Shp _ Up a eq_refl).
intros y E;change(y=a)in E;subst y;exact(conj Old Apart).
Qed.
End Qz179a.

Module Qz179b.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz11bc Qz4d Qz11bb Qz11b8 Qz11ae Qzc08.
Import Qz179a.
Theorem storage_add_suffix_physical_word {F} X(s0 s t:state 64 F)hp rows R out ad r slot idx nv ret base len a:
mapped s ->xgroup_inv X s0 s hp rows R out ->rows ad r ->has_word s(strlit "ad")ad ->
has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->contained_word base len a ->
(forall c k,instance_segments r c k ->segment_apart base len c k) ->
(forall b k,R b k ->w2n a+8<=w2n b \/w2n b+k<=w2n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Inv Hr Ad Slot Index Value Shape Query Low Width Bound Cell Diff Apart Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0062.Qz11ac.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(table_address r)))s)in *.
assert(Iu:xgroup_inv X s0 u hp rows R out)by exact(xinv_frame X s0 s u hp rows R out eq_refl Inv).
assert(T:has_word u(strlit "t")(table_address r))by(unfold u,has_word;apply local_at_set).
assert(K:has_word u(strlit "slot")slot)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Slot).
assert(I:has_word u(strlit "idx")idx)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite local_after_set by discriminate;exact Value).
pose proof(x_resident_any X s0 u hp rows R out ad r slot Iu Hr Query)as Key.
exact(storage_lookup_physical_word X s0 u last rows ad r hp R out slot idx nv ret base len a Iu Hr M T K I V Shape Key Low Width Bound Cell Diff Apart Rest).
Qed.
End Qz179b.

Module Qz179c.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1791 Qz1792 Qz1795 Qz114b Qz1105 Qz114a Qz1101 Qz378 Qz11b8 Qzc08 Qz17c.
Import Qz1796 Qz179b.
End Qz179c.

Module Qz179d.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz2ac Qz1103 Qz1107 Qz1108 Qz1e Qz662 Qz670.
Import Qz1104.
Import Qz1105 Qz111f Qz1120 Qz1135 Qz1102 Qz691.
Import Qz1136.
Import Qz1141.
Theorem fill_catalog_private_floor {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,gas_cell t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun _ p=>records p) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(fresh_private_account_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as(Lists & Range & Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(catalog_frame s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S) _).
intros b len x Own Cell;apply Before;unfold contained_word in Cell;specialize(Bounds b len Own);lia. }
pose proof(catalog_add_account caller ad stop segments records zones _ OldLists (fun b len Own=>proj2(proj2(Bounds b len Own))) ltac:(lia) Lists Range Apart)as Added.
assert(Wider:builder_index caller stop accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p)).
{ destruct Index as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun _ p=>added_record records ad p) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key Wider ltac:(intros;left;reflexivity) Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
assert(Final:builder_segments_agree caller t (with_builder_region segments ad stop)).
{ intros b len x Own Cell;change(memory(state_frame t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(initial_list_segments l1 l2 l3 d1 d2 d3);split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. split.
+ exists l1;split.
* unfold gas_cell;rewrite(Final ad (w2n stop-w2n ad) _ (or_intror(conj eq_refl eq_refl))) by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tab1);lia);lia).
destruct(New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))as(_ & _ & Bal & _);exact(proj1(proj2(proj1 Bal))).
* intros [] b len [[-> _]|[-> _]];lia.
+ intros b len a OldSeg Cell;rewrite(Final b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qz179d.

Module Qz179e.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1103 Qz1107 Qz1102 Qz1108 Qz1e Qz662 Qz670.
Import Qz2ac Qz1109 Qz110a.
Import Qz1136.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qz1116 Qz1104.
Import Qz1105 Qz111f Qz1135 Qz1120 Qz1141.
Import Qz179d Qz1142.
Theorem allocate_catalog_private_floor {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\(exists l,gas_cell t ad 16=Word l /\forall k b len,fresh k b len ->w2n l<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply catalog_frame;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(fill_catalog_private_floor start entry fin ad tab1 accounts rv segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun _ p=>records p) Mem Dom Endian In) EntryCatalog Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & (l & Offset & FloorList) & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Lists|lia| |auto|].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(state_frame t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. split.
+ exists l;split;[change(gas_cell(state_frame t)ad 16=Word l);rewrite Exit;exact Offset|exact FloorList].
+ intros b len a OldSeg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qz179e.

Module Qz179f.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1103 Qz1107 Qz1102 Qz1108 Qz1e Qz662 Qz670.
Import Qz2ac Qz1109 Qz110a.
Import Qz1115 Qz1117 Qz1104 Qz1118 Qz1119 Qz16.
Import Qz111f Qz1135 Qz1120 Qz1142.
Import Qz1136.
Import Qz179e Qz1143.
Definition private_catalog_creation {F}(s:state 64 F)ptr records zones (rs:word 64->Prop)(zs:list_zones):=
(forall p,rs p ->records p \/p=ptr) /\forall b len,catalog_regions rs zs b len ->
catalog_regions records zones b len \/exists l,gas_cell s ptr 16=Word l /\w2n l<=w2n b.
Theorem ensure_private_catalog_creation {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\directory_growth hp segments records zones more records' zones' /\private_catalog_creation t ptr records zones records' zones' /\builder_segments_agree s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun _ p=>records p) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr records Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,records,zones;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun _ p=>records p));rewrite Fr;exact In|split].
+ eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+ split;[exact Member|split;[apply directory_growth_refl|]]. split;[split;intros;left;assumption|]. intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun _ p=>records p))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(allocate_catalog_private_floor start entry fin hp accounts key (ValWord ptr) segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & (l & Slot & ListBase) & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(added_record records hp),(added_zones zones hp fresh);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun _ p=>added_record records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p [->|R];[right;lia|left;exact R]|apply region_transition_new_record;exact NewRange]]|]]. split.
-- split;[intros p [->|Old];tauto|].
intros b len (p & kind & A & Z);unfold added_zones in Z;destruct(decide(p=hp))as[->|N].
++ right;exists l;split;[change(gas_cell(state_frame t)hp 16=Word l);rewrite Exit;exact Slot|exact(ListBase kind b len Z)].
++ left;exists p,kind;destruct A as[Eq|Old];[congruence|auto].
-- intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qz179f.

Module Qz17a0.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1103 Qz1107 Qz1102 Qz1108 Qz1e Qz662 Qz670.
Import Qz2ac Qz1109 Qz110a.
Import Qz1115 Qz1117 Qz1104 Qz1118 Qz1119 Qz16.
Import Qz111f Qz1135 Qz1120 Qz1142.
Import Qz1143.
Import Qz1136.
Import Qz179f.
Theorem catalog_directory_ensure_private {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\
(forall b len,segments b len ->more b len) /\builder_segments_agree s t segments /\directory_growth hp segments records zones more rs zs /\private_catalog_creation t ptr records zones rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base Enter (H & Name & Floor & Bounds & Index & Lists) Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp Ms Layout)as Low.
destruct(ensure_private_catalog_creation start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia) Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Private & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|split;[exact Private|]]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_ensure_account,s)(proj1 Ms) eq_refl _ _ Run);exact Name.
Qed.
End Qz17a0.

Module Qz17a1.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qzc08 Qzd4 Qz17a0 Qz179f.
End Qz17a1.

Module Qz17a2.
Import Base Classical.
Import words.
Import panSem.
Import Qz111f Qz1136 Qz1104 Qz1105 Qz114a Qz670 Qzd4.
Open Scope N_scope.

Definition private_directory_piece {F}(s:state 64 F)(records:word 64->Prop)(b:word 64) len:=
(records b /\len=40) \/exists ad kind,records ad /\gas_cell s ad(account_list_offset kind)=Word b /\len=24.

Theorem private_directory_growth_apart {F}(t:state 64 F)hp top tab parts records zones more rs zs (c:word 64) k:
directory_growth hp parts records zones more rs zs ->catalog_directory t top tab more rs zs ->
w2n c+k<=w2n hp ->(forall ad,records ad ->segment_apart ad 40 c k) ->
(forall b len,catalog_regions records zones b len ->segment_apart b len c k) ->
forall b len,private_directory_piece t rs b len ->segment_apart b len c k.
Proof.
intros(_ & GrowRecords & GrowZones) (_ & _ & _ & _ & _ & Lists) Below Recs Zones b len [(R & ->)|(ad & kind & R & Slot & ->)].
- destruct(GrowRecords b R)as[Old|New];[exact(Recs b Old)|right;lia].
- destruct(catalog_header_cover t top more rs zs ad kind b Lists R Slot)as(base & n & Region & Start & End).
destruct(GrowZones base n(ex_intro _ ad(ex_intro _ kind(conj R Region))))as[Old|Fresh];[|right;lia].
destruct(Zones base n Old);[left|right];lia.
Qed.
End Qz17a2.

Module Qz17a3.
Import Base Classical.
Import words.
Import panSem.
Import Qz11b4 Qz1149 Qz184 Qz189 Qz5ae Qz672 Qz670 Qz675 Qz159 Qz4f Qz1 Qz676 Qz66f Qz16b Qzd4.
Open Scope N_scope.

Theorem account_table_piece_apart {F}(s:state 64 F) hp tab P vals parts b n c k:
accounts_state s hp tab P vals ->directory_table_piece s hp tab 20 24 parts b n ->
P c k ->segment_apart b n c k.
Proof.
intros Ac (ks & ns & ord & pos & cap & Layout & Limit & Min & Count & _ & Piece) Owned.
assert(Use:forall keys nodes order p capacity,insertion_table_layout s tab keys nodes order p 20 24 capacity ->
gas_cell s tab 80=Word(n2w capacity) ->w2n order+(capacity+1)*8<=w2n hp ->
separated_segments P tab 24 keys nodes order capacity ->segment_apart b n c k).
{ intros keys nodes order p capacity Other Read Bound Sep.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Other as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite Keys in Keys';injection Keys' as <-;rewrite Nodes in Nodes';injection Nodes' as <-;rewrite Order in Order';injection Order' as <-.
rewrite Count in Read;injection Read as Eq;rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);lia);subst capacity.
destruct(Sep c k Owned)as(T & K & N' & O).
destruct Piece as[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold segment_apart in *;tauto. }
destruct Ac as[(keys & nodes & order & half & Ly & Head & _ & _ & _ & _ & _ & End & Sep)|
((keys & nodes & order & half & p & next & Sep & ((Ly & Head) & _) & _ & _ & _ & _ & _ & _ & End) & _)].
- exact(Use _ _ _ _ _ Ly (proj2(Head 80(n2w(2*half)) ltac:(auto))) End Sep).
- exact(Use _ _ _ _ _ Ly (proj2(Head 80(n2w(2*half)) ltac:(auto))) End Sep).
Qed.

Import Qz11b7 Qzc08 Qz1105 Qz114a.
Theorem storage_directory_pieces_apart {F}(s:state 64 F)hp tab registry R X parts records zones rec r:
accounts_inv s hp tab registry R X ->registry rec r ->
(forall b len,(records b /\len=40 \/exists ad kind,records ad /\gas_cell s ad(account_list_offset kind)=Word b /\len=24) ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k)) ->
forall b len,directory_read_piece s hp tab parts records zones b len ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k).
Proof.
intros(_ & _ & Accounts) Row Other b len [Table|Memory];[|exact(Other b len Memory)].
split;intros c k Owned;apply(account_table_piece_apart s hp tab (prot_regions registry R X)(acc_vals registry) parts b len c k Accounts Table).
- right;right;exists rec,r;exact(conj Row(or_introl Owned)).
- left;exact Owned.
Qed.
End Qz17a3.

Module Qz17a4.
Import Base Classical.
Import words.
Import panSem.
Import Qz111f Qz1136 Qz1104 Qz1105 Qz114a Qz670 Qzd4 Qz179f Qz17a2 Qzc08 Qz11b3 Qz17a3 Qz11b7 Qz11ae Qzebc Qzeed Qze9a.

Open Scope N_scope.
Definition private_storage_apart (registry:word 64->table_instance->Prop) (R:word 64->N->Prop) records zones:=
forall c k,R c k \/(exists p r,registry p r /\instance_segments r c k) ->
(forall ad,records ad ->segment_apart ad 40 c k) /\forall b len,catalog_regions records zones b len ->segment_apart b len c k.

Theorem ensured_storage_separation {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr r:
xgroup_inv X origin s hp rows R out ->catalog_directory s hp tab parts records zones ->
accounts_inv u h tab nextrows R X ->nextrows ptr r ->catalog_directory u h tab more rs zs ->
(rows ptr r \/exists l,ptr=hp /\gas_cell u ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
directory_growth hp parts records zones more rs zs ->private_catalog_creation u ptr records zones rs zs ->
private_storage_apart rows R records zones ->forall b len,directory_read_piece u h tab more rs zs b len ->
(forall c k,instance_segments r c k ->segment_apart b len c k) /\(forall c k,R c k ->segment_apart b len c k).
Proof.
intros Group Cat Accounts Row Current Origin Grow (Created & NewZones) Apart.
refine(storage_directory_pieces_apart u h tab nextrows R X more rs zs ptr r Accounts Row _).
intros b len Private.
assert(Old:forall c k,w2n c+k<=w2n hp ->(R c k \/exists p q,rows p q /\instance_segments q c k) ->segment_apart b len c k).
{ intros c k End Member;destruct(Apart c k Member)as(Rec & Zones).
exact(private_directory_growth_apart u hp h tab parts records zones more rs zs c k Grow Current End Rec Zones b len Private). }
split.
- intros c k Seg;destruct Origin as[Existing|(l & -> & Offset & Extent)].
+ apply Old;[|right;exists ptr,r;auto].
destruct(proj1(proj1(proj1 Group))ptr r Existing)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(row_segment_bounds s hp r c k Ready Seg))).
+ destruct(Extent c k Seg)as(Low & High);destruct Cat as(_ & _ & _ & Bounds & _ & Catalog).
destruct Catalog as[Lists Recs Coverage RecordApart ListApart Limit].
destruct Private as[(Member & ->)|(ad & kind & Member & Slot & ->)].
* destruct(Created b Member)as[Was| ->];[|left;exact Low].
destruct(Recs b Was)as(v & n & O & Start & End);specialize(Bounds v n O);left;lia.
* destruct(catalog_header_cover u h more rs zs ad kind b (proj2(proj2(proj2(proj2(proj2 Current))))) Member Slot)as(v & n & Zone & Start & End).
destruct(NewZones v n(ex_intro _ ad(ex_intro _ kind(conj Member Zone))))as[(q & j & Src & Z)|(l' & Observed & Floor)].
-- specialize(Limit q j v n Src Z);left;lia.
-- rewrite Offset in Observed;injection Observed as <-;right;lia.
- intros c k L;apply Old;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|left;exact L].
Qed.
End Qz17a4.

Module Qz17a5.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1791 Qz1792 Qz1795 Qz114b Qz1105 Qz114a Qz1101 Qz378 Qz11b8 Qzc08 Qz17c.
Import Qz1796 Qz179b.
Import Qz17a1 Qz17a4.
End Qz17a5.

Module Qz17a6.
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
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz15bc.

Import Qz1783.
Theorem registered_scan_transports_witness {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top (X:word 64->N->Prop) extra (post:word 64->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns extra ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall parts records zones old fresh,extra hp parts records zones ->catalog_directory s hp dir parts records zones ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
exists more rs zs,directory_growth hp parts records zones more rs zs /\catalog_directory t top dir more rs zs /\post top more rs zs) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns post.
Proof.
intros owns M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & Evidence) & IX) H Stop Al Span Cover DirCover IxCover G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg ((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & n' & O & Word);exact(Keep b n' a O Word). }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg Word;apply Read;right;right;right;exists r,b,k;auto. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] W;apply Read;unfold lookup_layout_cell;tauto. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
destruct(DirCover parts records zones old fresh Evidence Dir B T Group Sep)as(more & rs & zs & Step & Dt & Post).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more rs zs b k).
{ intros b k O;pose proof O as((q & m & Q & A & E) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q m Q).
apply(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ O ltac:(lia)Step). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a Seg Word;exact(Keep b k a(IxCover index Name Ready b k Seg) Word). }
assert(HeatT:catalog_warm_rows t top more rs zs msg).
{ split;[exact(Protect _ _ (proj1 Heat))|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|intros b k S;apply Protect;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I b k S)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,more,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros r I b k S;apply Protect;exact(Sep r I b k S).
- rewrite G by(cbn;tauto);exact Name.
- intros b k S;apply Protect;exact(Safe b k S).
- exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- exact(conj(conj (Protect _ _ Packet) HeatT) Post).
Qed.
End Qz17a6.

Module Qz17a7.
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
Import Qz11b6 Qz11b5 Qz11ac Qz10f8 Qz6a4 Qz10fe Qz62a Qz10fc Qz10fb Qz378 Qz159 Qz4f Qz1 Qz81 Qze1 Qz6a5 Qz11ae Qze3 Qz54 Qz18 Qz5 Qz3 Qz4a Qzd4.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem ensure_account_publish_storage_extent {F}(s t:state 64 F)ad tab1 ret:
mapped s ->heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(ensure_fields,s)=(Some(panSem.Return ret),t) ->
exists (caller fin:state 64 F) tab2 l1 l2 l3 d1 d2 d3 stop,stored_record_table caller ad tab1 l1(Build_record_table 0 32 32 4) /\heap_aligned caller /\FLOOKUP(locals caller)(strlit "addr")=FLOOKUP(locals s)(strlit "addr") /\reached ensure_fields s ensure_publish caller /\evaluate(ensure_publish,caller)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\mapped caller /\has_word caller(strlit "ad")ad /\heap_ptr_at caller stop /\w2n tab1+88<=w2n tab2 /\w2n tab2+88<=w2n l1 /\
w2n l1+24<=w2n d1 /\w2n d1+160<=w2n l2 /\w2n l2+24<=w2n d2 /\w2n d2+64<=w2n l3 /\w2n l3+24<=w2n d3 /\w2n d3+48<=w2n stop<=w2n heap_limit /\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->fresh_builder_account caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(table_stage_frame_tail_addr s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia) Old Run)as(u & fin1 & tab2 & P1 & (Mu & Hu & Au & AdU & Space1 & T1 & Keep1) & Tail1 & Mem & KA1).
destruct(assigned_table_stage_tail_addr u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1) Au AdU ltac:(lia) ltac:(lia) Tail1)
as(v & l1 & P2 & (Mv & Hv & Av & AdV & Space2 & T2 & Keep2) & Tail2 & KA2).
destruct(ensure_list_frame_publication_ready v fin1 ad l1 ret Mv Hv (proj2 Space2) AdV ltac:(lia) Tail2)
as(caller & fin & l2 & l3 & d1 & d2 & d3 & stop & HA & KA3 & P3 & Publish & Exit & Mc & AdC & Hc & L1 & S1 & L2 & S2 & L3 & S3 & Keep3 & Lists).
assert(T1v:stored_record_table v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(carry_empty_builder_table u v ad tab1 tab2 l1 0 [8] Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->stored_record_table v ad tab l1(Build_record_table off 32 32 4) ->
stored_record_table caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(carry_empty_builder_table v caller ad tab l1 stop off [16;24;32] Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split.
{ apply(carry_empty_builder_table v caller ad tab1 l1 l1 0 [16;24;32] Mv Mc T1v);try lia;try solve[cbn;intuition lia];exact Keep3. }
split;[exact HA|];split;[rewrite KA3,KA2,KA1;reflexivity|];split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1 (reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite frame_slot_offset in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i [<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Qz17a7.

Module Qz17a8.
Import Base Classical.
Import words.
Import panSem.
Import Qz11b4 Qz1149 Qz184 Qz189 Qz5ae Qz672 Qz670 Qz675 Qz159 Qz4f Qz1 Qz676 Qz66f Qz16b Qzd4.
Open Scope N_scope.

Import Qz17a3 Qz11b8 Qz111f Qz1102 Qz1140.
Lemma accounts_at_table_piece {F}(s:state 64 F)hp dir P vals ks ns ord half b n:
accounts_at s hp dir P vals ks ns ord half ->
table_segment dir ks ns ord(2*half)24 b n ->directory_table_piece s hp dir 20 24 P b n.
Proof.
intros[(Ly & Head & _ & Min & _ & _ & _ & End & Sep)|
(pos & next & Sep & ((Ly & Head) & _) & _ & _ & Min & _ & _ & _ & End & _)] Piece.
- exists ks,ns,ord,(n2w 0),(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half)) ltac:(auto)))(conj Sep Piece)).
- exists ks,ns,ord,pos,(2*half);split;[exact Ly|split;[exact End|split;[lia|]]];exact(conj(proj2(Head 80(n2w(2*half)) ltac:(auto)))(conj Sep Piece)).
Qed.

Lemma account_table_apart_catalog_zone {F}(s:state 64 F)hp dir P vals ks ns ord half parts records zones b n ad k p len:
accounts_at s hp dir P vals ks ns ord half ->table_segment dir ks ns ord(2*half)24 b n ->
catalog_directory s hp dir parts records zones ->records ad ->zones ad k p len ->segment_apart b n p len.
Proof.
intros AT Seg (_ & _ & _ & _ & Index & Lists) Rec Zone.
destruct(catalog_coverage _ _ _ _ _ Lists ad k p len Rec Zone)as(q & span & Protected & Start & End).
pose proof(accounts_at_table_piece s hp dir P vals ks ns ord half b n AT Seg)as Piece.
pose proof(account_table_piece_apart s hp dir parts (framed_builder_value s parts (fun _ x=>records x)) P b n q span Index Piece Protected)as [Before|After];unfold segment_apart;lia.
Qed.
End Qz17a8.

Module Qz17a9.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import Qz11b4 Qz11b8 Qz17a8 Qz17a3 Qz670 Qz672 Qz184 Qz11ab Qz1102 Qz111f Qz662 Qz3 Qz159 Qz1 Qzd4 Qz18 Qz4f.
Open Scope N_scope.

Lemma accounts_with_both_regions {F}(s:state 64 F)hp tab P Q v w:
sourceBase<=w2n tab ->accounts_state s hp tab P v ->accounts_state s hp tab Q w ->
accounts_state s hp tab(fun b len=>P b len \/Q b len)v.
Proof.
intros Low A B;destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
assert(Sep:separated_segments (fun b len=>P b len \/Q b len)tab 24 ks ns ord(2*half)).
{ apply separated_from_parts;intros b n [Own|Own] c k Seg.
- exact(proj2(proj2(proj2(accounts_at_segments s hp tab P v ks ns ord half Low AT c k Seg)))b n Own).
- exact(account_table_piece_apart s hp tab Q w P c k b n B (accounts_at_table_piece s hp tab P v ks ns ord half c k AT Seg)Own). }
destruct AT as[(Ly & Hd & Em & Mn & Ak & An & Ao & End & _)|
(pos & next & _ & Ready & Nx & Twice & Mn & Ak & An & Ao & End & Rows)].
- left;exact(conj Ly(conj Hd(conj Em(conj Mn(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- right;exists pos,next;exact(conj Sep(conj Ready(conj Nx(conj Twice(conj Mn(conj Ak(conj An(conj Ao(conj End Rows))))))))).
Qed.

Definition physical_account_query {F}(s:state 64 F)(hp tab key:word 64):=
exists (Q:word 64->N->Prop) vals,accounts_state s hp tab Q vals /\
(forall b len,Q b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall a,query_words key 20 a ->exists b len,Q b len /\contained_word b len a.

Lemma physical_account_query_frame {F}(s t:state 64 F)hp top tab key:
physical_account_query s hp tab key ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->physical_account_query t top tab key.
Proof.
intros(Q & vals & A & Fits & Cover) Grow Dom Byte Keep.
exists Q,vals;split;[exact(accounts_state_frame_extend s t hp top tab Q Q vals vals A Grow Dom Byte (fun b len O=>or_introl O)(fun v O=>O)Keep)|].
split;[intros b len O;specialize(Fits b len O);lia|exact Cover].
Qed.

Lemma catalog_physical_account_query {F}(s:state 64 F)hp tab parts records zones key:
catalog_directory s hp tab parts records zones ->
(forall a,query_words key 20 a ->exists b len,parts b len /\contained_word b len a) ->physical_account_query s hp tab key.
Proof.
intros(_ & _ & _ & Fits & Index & Lists) Cover.
exists parts,(framed_builder_value s parts(fun _ ad=>records ad));exact(conj Index(conj Fits Cover)).
Qed.

Theorem accounts_publish_physical_key {F}(s t:state 64 F) heap acc owns vals key ad ret:
accounts_state s heap acc owns vals ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n acc ->
mapped s ->has_word s(strlit "t")acc ->has_word s(strlit "key")key ->has_word s(strlit "value")ad ->vals ad ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\accounts_state t stop acc owns vals /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros State Bounds (Q & vs & Other & QB & Qry) Fit Hp Al Limit Base M T K V Own Run.
destruct(accounts_publish s t heap acc (fun b len=>owns b len \/Q b len) vals key ad ret
(accounts_with_both_regions s heap acc owns Q vals vs Base State Other)
ltac:(intros b len [I|I];[apply Bounds|apply QB];exact I)
ltac:(intros a W;destruct(Qry a W)as(b & n & I & C);exists b,n;exact(conj(or_intror I)C))
Fit Hp Al Limit Base M T K V Own Run)as(top & H & A & Span & Both & Keep).
exists top;refine(conj H(conj A(conj Span(conj _ (fun b n a I=>Keep b n a(or_introl I)))))).
exact(accounts_state_frame_extend t t top top acc _ owns vals vals Both(N.le_refl _)eq_refl eq_refl (fun b n I=>or_introl(or_introl I))(fun v I=>I)(fun a _=>eq_refl)).
Qed.
End Qz17a9.

Module Qz17aa.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17a7 Qz11b7.
Import Qz17a9.
Theorem storage_ensure_allocate_physical_key {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows', (exists r l,ptr=heap /\ rows' ptr r /\(forall p q,rows' p q ->rows p q \/(p=ptr /\q=r)) /\gas_cell t ptr 16=Word l /\
forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\acc_vals rows' ptr /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv(Acc & Base & AS) M K Q Fit Run.
pose proof Inv as(G & Reg);pose proof Reg as(Below & Data & Disj & Formed & Ro & Hp & Al & Limit).
pose proof(accounts_below s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1 & _ & O3).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & Args & Look & CallA & Tail & ->).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl CallA)as(p & Ptr & Grow & Lim2 & -> & Mem & Gz) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold heap_ptr_at in Hp';rewrite Hp' in Ptr;injection Ptr as <-.
set(tab1:=heap_next heap(n2w 40)) in *.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ CallA M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite local_after_set by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ & _ & BeZ & _).
destruct(ensure_account_publish_storage_extent entry u heap tab1 _ Me He ltac:(unfold sourceBase in *;lia) Lim2 ltac:(apply aligned_align)(bind_same _ _ _) Grow Tail)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & Extent & HA & KA & At & Pub & FrU & Mc & AdC & Hc & Bd1 & Bd2 & Bd3 & Bd4 & Bd5 & Bd6 & Bd7 & (Bd8 & Bd9) & Before & Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries & Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Me) Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(xgroup_state_step X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1 & _ & Lfirst & _).
destruct T1 as((Dom0 & Cell0) & T88 & Empty1).
destruct(empty_storage_row caller l1 tab1 R no_segments ltac:(unfold sourceBase in *;lia) (proj2(proj2 Extent))
ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks & ns & ord & half & St & Segs).
assert(Upper:forall c k,instance_segments(fresh_row tab1 ks ns ord half)c k ->w2n c+k<=w2n l1).
{ intros c k S;exact(proj2(proj2(row_segment_bounds caller l1 _ c k (proj1(proj2 St)) S))). }
assert(StHigh:reusable_storage_state caller stop (fresh_row tab1 ks ns ord half) R).
{ destruct St as(Width & Ready & Apart & Own);exact(conj Width(conj(raise_row_bound caller l1 stop _ Ready ltac:(lia))(conj Apart Own))). }
set(rn:=fresh_row tab1 ks ns ord half) in *.
assert(Cell:memory caller heap=Word(table_address rn)).
{ unfold gas_cell in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(xgroup_add_row X s0 caller heap stop rows R heap rn G1(N.le_refl _) ltac:(lia) ltac:(change(w2n heap+40<=w2n tab1);lia) ltac:(lia)
Cell DomH StHigh ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia) Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb)))) ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap /\q=rn)) in *.
pose proof(HA stop Hc)as AlC.
assert(RegC:storage_regions_inv caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold contained_word in Ca;lia. }
assert(InvC:xgroup_inv X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:accounts_state caller stop acc(prot_regions rows' R X)(acc_vals rows')).
{ apply(accounts_state_frame_extend s caller heap stop acc _ _ _ _ AS ltac:(lia) DomC BeC);[|intros v(r & H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec & r & [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
unfold ensure_publish in Pub.
destruct(returning_sequence(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid & CallP & Back).
destruct(call_none _ _ _ _ CallP)as(b2 & ls2 & rt2 & v2 & z2 & EntryP & BodyP & ->).
pose proof EntryP as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mc),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in * end.
destruct(accounts_publish_physical_key en2 z2 stop acc(prot_regions rows' R X)(acc_vals rows')key heap v2 ASc(prot_bounds X s0 caller stop rows' R out InvC)
(physical_account_query_frame s caller heap stop acc key Q ltac:(lia) DomC BeC MemKeep) Fit Hc AlC Bd9 ltac:(lia) Mc
eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity) BodyP)as(stop2 & Ht2 & At2 & Bound2 & AS2 & Keep2).
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2 & _ & Be2 & _).
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as <-.
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(function_body guestFn_htab_set,en2)(proj1 Mc) setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:state_frame(set_locals(locals caller)z2)=state_frame z2)by reflexivity.
assert(FinalFrame:state_frame u=state_frame z2)by(rewrite FrU,(return_state _ _ _ _ Back);reflexivity).
exists stop2,rows';split.
{ exists rn,l1;split;[reflexivity|split;[right;split;reflexivity|split;[intros p q D;exact D|split]]].
- change(memory u (heap+n2w 16)%w=Word l1);rewrite(f_equal(fun st=>memory st (heap+n2w 16)%w)FinalFrame:memory u _=memory z2 _).
rewrite(Keep2 heap 24 _);[exact(proj1(proj2(proj1 Lfirst)))|right;right;exists heap,rn;split;[right;auto|right;auto]|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tab1);lia);lia.
- intros c k In;pose proof(Segs c k In);split;[change(w2n tab1<=w2n c)in H;lia|exact(Upper c k In)]. }
split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:state_frame u=state_frame z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(xinv_frame X s0 z2);[transitivity(state_frame u);[reflexivity|exact Fin]|].
split;[exact(xgroup_prot_frame X s0 caller z2 stop stop2 rows' R G2 ltac:(lia) Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- assert(AI:accounts_inv z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)stop2 acc rows' R X);
replace(state_frame T)with(state_frame z2)by(rewrite <-Fin;reflexivity) end.
exact AI.
Qed.
End Qz17aa.

Module Qz17ab.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17a7 Qz11b7.
Import Qz17aa.
Import Qz17a9.
Theorem storage_ensure_account_physical_key {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
physical_account_query s heap acc key ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Inv AI M K Q Fit Run.
pose proof AI as(Acc & Base & AS).
rewrite ensure_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
pose proof(accounts_outer s heap acc rows R X AS)as Outer.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by exact(xinv_frame X s0 s s1 heap rows R out F1 Inv).
assert(A1:accounts_inv s1 heap acc rows R X)by(change(accounts_inv(state_frame s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(K1:has_word s1(strlit "addr")key)by(unfold has_word,s1;rewrite local_after_set by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(return_value_eval _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(return_frame _ _ _ _ Gd)as Fu.
exists heap,rows;split;[intros;left;assumption|];split;[lia|split;[intros rec r H;exact H|split;[destruct Own as(r & H);exists r;exact(conj H(or_introl H))|split]]].
+ apply(xinv_frame X s0 s1);[exact Fu|exact I1].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap acc rows R X);
replace(state_frame T)with(state_frame s1)by(rewrite <-Fu;reflexivity) end.
exact A1.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
assert(Q1:physical_account_query s1 heap acc key)by(change(physical_account_query(state_frame s1)heap acc key);rewrite F1;exact Q).
destruct(storage_ensure_allocate_physical_key X s0 s1 u heap rows R out acc key ptr I1 A1 M1 K1 Q1 Fit Tail)as(heap' & rows' & (r & l & Eq & Row & Class & Field & Bounds) & Le & Incl & Own & I2 & A2).
exists heap',rows';split;[intros p q Member;destruct(Class p q Member)as[Old|(-> & ->)];[now left|right;exists l;auto]|];split;[exact Le|split;[exact Incl|split;[exists r;split;[exact Row|right;exists l;exact(conj Eq(conj Field Bounds))]|split]]].
+ apply(xinv_frame X s0 u);[reflexivity|exact I2].
+ lazymatch goal with |-accounts_inv ?T _ _ _ _ _=>change(accounts_inv(state_frame T)heap' acc rows' R X);
replace(state_frame T)with(state_frame u)by reflexivity end.
exact A2.
Qed.

Theorem storage_ensure_account_registry {F} X(s0 s t:state 64 F) heap rows R out acc key ptr:
xgroup_inv X s0 s heap rows R out ->accounts_inv s heap acc rows R X ->mapped s ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists heap' rows',(forall p q,rows' p q ->rows p q \/exists l,p=ptr /\ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments q c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\(exists r,rows' ptr r /\ (rows ptr r \/ (exists l,ptr=heap /\gas_cell t ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l))) /\
xgroup_inv X s0 t heap' rows' R out /\accounts_inv t heap' acc rows' R X.
Proof.
intros Group Accounts M Key Query Fit Run.
refine(storage_ensure_account_physical_key X s0 s t heap rows R out acc key ptr Group Accounts M Key _ Fit Run).
exists (prot_regions rows R X),(acc_vals rows);split;[exact(proj2(proj2 Accounts))|split].
- exact(prot_bounds X s0 s heap rows R out Group).
- intros a W;destruct(Query a W)as(b & n & I & C);exists b,n;exact(conj(or_intror(or_introl I))C).
Qed.
End Qz17ab.

Module Qz17ac.
Import Base Classical.
Import words.
Import panSem.
Import Qz111f Qz1136 Qz1104 Qz1105 Qz670 Qzd4 Qz179f Qz17a4 Qzc08 Qz11b3 Qz11b7 Qz11ae Qzebc.
Open Scope N_scope.

Theorem private_storage_after_ensure {F} X(origin s u:state 64 F)hp h rows nextrows R out tab parts records zones more rs zs ptr:
xgroup_inv X origin s hp rows R out ->catalog_directory s hp tab parts records zones ->
catalog_directory u h tab more rs zs ->directory_growth hp parts records zones more rs zs ->
private_catalog_creation u ptr records zones rs zs ->
(forall p r,nextrows p r ->rows p r \/exists l,p=ptr /\ptr=hp /\gas_cell u ptr 16=Word l /\
forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) ->
private_storage_apart rows R records zones ->private_storage_apart nextrows R rs zs.
Proof.
intros Group Cat Dir (_ & GrowRecords & GrowZones) (Created & NewZones) Registry Apart c k Source.
destruct Cat as(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]).
assert(Carry:w2n c+k<=w2n hp ->(R c k \/exists p r,rows p r /\instance_segments r c k) ->
(forall ad,rs ad ->segment_apart ad 40 c k) /\forall b len,catalog_regions rs zs b len ->segment_apart b len c k).
{ intros End Member;destruct(Apart c k Member)as(OldRec & OldZone);split.
- intros p Known;destruct(GrowRecords p Known);[apply OldRec;assumption|right;lia].
- intros b len Known;destruct(GrowZones b len Known);[apply OldZone;assumption|right;lia]. }
destruct Source as[L|(p & r & Member & Seg)].
- apply Carry;[exact(proj2(proj2(proj1(proj2 Group)c k L)))|auto].
- destruct(Registry p r Member)as[Was|(l & -> & -> & Field & Ext)].
+ apply Carry;[|right;exists p,r;auto].
destruct(proj1(proj1(proj1 Group))p r Was)as(_ & _ & (_ & Ready & _) & _).
exact(proj2(proj2(row_segment_bounds s hp r c k Ready Seg))).
+ destruct(Ext c k Seg)as(Low & High);split.
* intros ad Known;destruct(Created ad Known)as[Old| ->];[|left;exact Low].
destruct(Recs ad Old)as(b & n & O & Start & End);specialize(Bounds b n O);left;lia.
* intros b len Known;destruct(NewZones b len Known)as[(p & j & Old & Z)|(l' & Seen & Start)].
-- specialize(Limit p j b len Old Z);left;lia.
-- rewrite Field in Seen;injection Seen as <-;right;lia.
Qed.

Theorem private_storage_after_update {F}(s:state 64 F)hp tab parts records zones rows rows' R R':
catalog_directory s hp tab parts records zones ->private_storage_apart rows R records zones ->
(forall c k,R' c k -> R c k \/w2n hp<=w2n c) ->
(forall p r,rows' p r ->forall c k,instance_segments r c k ->
(exists old,rows p old /\instance_segments old c k) \/w2n hp<=w2n c) ->
private_storage_apart rows' R' records zones.
Proof.
intros(_ & _ & _ & Bounds & _ & [Lists Recs Covers RA LA Limit]) Apart Regions Registry c k Source.
assert(New:w2n hp<=w2n c ->(forall ad,records ad ->segment_apart ad 40 c k) /\
forall b len,catalog_regions records zones b len ->segment_apart b len c k).
{ intros Start;split.
- intros ad Old;destruct(Recs ad Old)as(b & n & O & B & E);specialize(Bounds b n O);left;lia.
- intros b len(p & j & Member & Z);specialize(Limit p j b len Member Z);left;lia. }
destruct Source as[L|(p & r & Member & Seg)].
- destruct(Regions c k L)as[Old|Above];[apply Apart;auto|exact(New Above)].
- destruct(Registry p r Member c k Seg)as[(old & O & Sg)|Above];[apply Apart;right;exists p,old;auto|exact(New Above)].
Qed.
End Qz17ac.

Module Qz17ad.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qzc08 Qzd4 Qz17a0 Qz179f.
Import Qz17ab Qz17ac Qz17a4.
Theorem storage_add_registered_directory_prefix {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial add_body s ->
xgroup_inv X s0 s hp rows R out ->accounts_inv s hp acc rows R X ->catalog_directory s hp acc segments records zones ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->
(forall a,query_words key 20 a ->exists b n,segments b n /\contained_word b n a) ->
private_storage_apart rows R records zones ->evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
exists u last ptr top nextrows more rs zs r,
reached add_body s after_ensure u /\evaluate(after_ensure,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
has_word u(strlit "ad")ptr /\nextrows ptr r /\rs ptr /\ (rows ptr r \/exists l,ptr=hp /\gas_cell u ptr 16=Word l /\forall c k,instance_segments r c k ->w2n ptr+40<=w2n c /\w2n c+k<=w2n l) /\private_catalog_creation u ptr records zones rs zs /\private_storage_apart nextrows R rs zs /\
xgroup_inv X s0 u top nextrows R out /\ accounts_inv u top acc nextrows R X /\
directory_growth hp segments records zones more rs zs /\catalog_directory u top acc more rs zs /\
builder_segments_agree s u segments /\
w2n hp<=w2n top /\(forall k,k<>strlit "ad" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Base Root Inv AI Cat K Fit QX QC Apart Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(reached_root add_body s)as At;rewrite write_body_shape in At,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & b & ls & rt & val & mid & last & Args & Look & Visit & Call1 & Post & Tail & Exit & Cl).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[ProofBatch0062.Qz11ac.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct val as[[ptr]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Ien:xgroup_inv X s0 en hp rows R out)by exact(xinv_frame X s0 s en hp rows R out eq_refl Inv).
assert(Aen:accounts_inv en hp acc rows R X)by(change(accounts_inv(state_frame en)hp acc rows R X);exact AI).
assert(Cen:catalog_directory en hp acc segments records zones)by exact(catalog_directory_same_frame s en hp acc segments records zones eq_refl Cat).
destruct(storage_ensure_account_registry X s0 en mid hp rows R out acc key ptr Ien Aen Ms eq_refl QX Fit Call1)as(top & nextrows & Class & Le & Inc & (r & Fresh & Origin) & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
change(reached add_body s (function_body guestFn_bal_ensure_account) en)in Visit.
destruct(catalog_directory_ensure_private initial en mid hp acc segments records zones key ptr M Base(reached_trans _ _ _ _ _ _ Root Visit) Cen Al Limit eq_refl QC Fit Call1)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in * end;exists u,last,ptr,stop,nextrows,more,rs,zs,r.
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply local_at_set|split;[exact Fresh|split;[exact Rec|split;[exact Origin|split;[exact Private|split;[exact(private_storage_after_ensure X s0 s mid hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart)|]]]]]]]]].
split;[exact(xinv_frame X s0 mid u stop nextrows R out eq_refl Ig)|split;[change(accounts_inv(state_frame u)stop acc nextrows R X);exact Ag|split;[exact Growth|split;[exact(catalog_directory_same_frame mid u stop acc more rs zs eq_refl Final)|split;[exact Agree|split;[exact Le|intros name Other;unfold u;rewrite local_after_set by exact Other;reflexivity]]]]]].
Qed.
End Qz17ad.

Module Qz17ae.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17a7 Qz11b7.
Import Qz11b1 Qz66e.
Theorem storage_insert_region_origin {F} X(s0 s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qzc08.table_stride r0)key 32 ->
mapped s ->has_word s(strlit "t")(table_address r0) ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->R w 24 ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r1,(forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\table_address r1=table_address r0 /\xgroup_inv X s0 t stop(replace_row rows rec0 r1)R out.
Proof.
intros a0(G & Reg) H0 Rel M T K V Rv Run.
pose proof G as((Rows & _) & _);destruct(Rows rec0 r0 H0)as(_ & _ & (B32 & Row & Apart & Owned) & _).
pose proof Reg as(Below & _ & _ & _ & _ & Hp & Al & Limit).
rewrite <-B32 in Rel,Owned.
destruct(valued_set_resident_key s t heap r0 key w ret(fun l=>R l 24)Row Hp Al Limit Rel M T K V Rv Owned Run)as(Rows' & Out).
pose proof(reusable_set_segment s t heap r0 key w ret(proj1 Row)Hp Limit M T K V Run)as Frame.
assert(Keep:forall b len x,R b len ->contained_word b len x ->memory t x=memory s x).
{ intros b len x Rb Cx;destruct(Below b len Rb)as(B1 & B2 & B3).
exact(Frame b len x B1 B2 B3(proj1(apart_as_segments R r0)Apart b len Rb)Cx). }
destruct(setter_keeps_frontier(w2n heap)s t _ M(ex_intro _ heap(conj Hp(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & H & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M(ex_intro _ heap(conj Hp Al))Run Logic.I)as(h & P & Ah).
rewrite H in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Reg':storage_regions_inv t stop R out)by exact(regions_kept s t heap stop R out Reg H Ah ltac:(lia) Keep).
destruct Rows' as[Same|(nodes & order & stop' & H' & _ & Grown)].
- exists stop,r0;split;[intros;left;assumption|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r0 G H0 Grows Dom Be Frame);[|reflexivity|intros c k S;left;exact S].
split;[exact B32|split;[exact(raise_row_bound t heap stop r0 Same Grows)|split;[exact Apart|rewrite <-B32;exact Out]]].
- unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
set(r1:=Qzed5.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,Qzed5.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,Qzed5.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.
End Qz17ae.

Module Qz17af.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.
Import Qz11b3 Qz11b1 Qz66e Qz1797 Qzefe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz17ae.
Theorem storage_miss_region_origin {F} X(s0 s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32 ->
evaluate(write_miss,s)=(None,u) ->
exists stop R1 r1,(forall c k,R1 c k ->R c k \/w2n heap<=w2n c) /\(forall c k,instance_segments r1 c k ->instance_segments r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R1 b len) /\table_address r1=tab /\xgroup_inv X s0 u stop(replace_row rows rec0 r1)R1 out /\
R1 heap 24 /\FLOOKUP(locals u)(strlit "l")=Some(ValWord heap) /\
forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv H0 M T K Rel Run.
unfold write_miss in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Call _ (strlit "lst_new") _,s))as[[res0|] w]eqn:First in Run;[discriminate Run|].
destruct(assignment_call _ _ _ _ _ First)as(vs & pc & ls & sh & val & u4 & Args & Look & Body & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in * end.
assert(Me:mapped en1)by exact M.
assert(Ie:xgroup_inv X s0 en1 heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(storage_new_list_above X s0 en1 u4 rows heap R out val Ie Me(xinv_floor X s0 _ _ _ _ _ Inv) eq_refl eq_refl Body)
as(data & hp & DataAbove & -> & Grow & Inv1 & Rh & Incl1).
set(w:=set_var(strlit "l")(ValWord heap)(set_locals(locals s)u4))in *.
assert(Iw:xgroup_inv X s0 w hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 u4);[reflexivity|exact Inv1]).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite local_after_set by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite local_after_set by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord heap))by(unfold w;apply local_at_set).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite local_after_set by exact Nk;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(D4 & _ & _ & _ & _ & _ & C4 & _).
assert(Mw:mapped w)by(split;[change(code u4=guest_table);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
clearbody w.
destruct(call_none _ _ _ _ Run)as(b & ls2 & rt & v & z & Entry & Body2 & ->).
pose proof Entry as(vs2 & Args2 & Look2 & Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 Mw),set_decl in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in * end.
assert(Me2:mapped en2)by exact Mw.
assert(Ie2:xgroup_inv X s0 en2 hp rows(new_list_regions R heap data)out)by(apply(xinv_frame X s0 w);[reflexivity|exact Iw]).
destruct(storage_insert_region_origin X s0 en2 z hp rows(new_list_regions R heap data)out rec0 r key heap v Ie2 H0(resident_raise _ heap hp _ _ _ _ _ _ 32 Rel ltac:(lia))
Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop & r1 & Regions & Grow2 & Addr & Inv2).
exists stop,(new_list_regions R heap data),r1;split;[intros b k [Old|[[-> _]|[-> _]]];auto;right;lia|split;[intros c k Seg;destruct(Regions c k Seg);[left;assumption|right;lia]|]]. split;[lia|split;[exact Incl1|split;[exact Addr|split;[|split;[exact Rh|split]]]]].
- apply(xinv_frame X s0 z);[reflexivity|exact Inv2].
- exact Lw.
- exact Ow.
Qed.
End Qz17af.

Module Qz17b0.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17a7 Qz11b7.
Import Qz11bb Qz4b7.
Theorem storage_upsert_region_origin {F} X(s0 s u:state 64 F) rows heap R out l idx nv ret:
xgroup_inv X s0 s heap rows R out ->mapped s ->R l 24 ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
evaluate(write_upsert,s)=(Some(panSem.Return ret),u) ->
exists stop R',(forall b k,R' b k ->R b k \/w2n heap<=w2n b) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\xgroup_inv X s0 u stop rows R' out.
Proof.
intros Inv M Rl L I V Shp Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z2 & u6 & Args & Look & Body & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Me:mapped en)by exact M.
assert(Ie:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
destruct(xgroup_inv_upsert X s0 en z2 rows heap R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)
as(stop & base & slots & ptr & -> & Grow & Inv2 & Rb & Start & End & Slots & Incl).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in *.
assert(I6:xgroup_inv X s0 s6 stop rows(upsert_regions R heap base slots)out)by(apply(xinv_frame X s0 z2);[reflexivity|exact Inv2]).
assert(He:has_word s6(strlit "e")ptr)by(unfold has_word,s6;apply local_at_set).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite local_after_set by discriminate;exact V).
clearbody s6.
destruct(returning_sequence(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))) _ _ _ eq_refl Tail)as(u7 & Store & Ret).
assert(A:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(increment_eval s6(strlit "e")ptr(n2w 8)He).
pose proof I6 as(_ & Below6 & _).
destruct(Below6 base(slots*40)Rb)as(_ & _ & B3).
pose proof(w2n_lt stop)as HS.
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(bounded_store_effect _ _ s6 u7 None(ptr+n2w 8)%w 32 A ltac:(rewrite frame_slot_offset by lia;lia) Width Store)as(GlobS & Other).
destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Glob.
assert(P8:w2n(ptr+n2w 8)%w=w2n ptr+8)by(rewrite frame_slot_offset by lia;reflexivity).
pose proof(xgroup_inv_interval_write X s0 s6 u7 rows stop _ out base(slots*40)(w2n(ptr+n2w 8)%w)32 I6 Rb ltac:(lia) ltac:(lia) ltac:(lia) Dom Endian Glob Other)as I7.
rewrite(return_state _ _ _ _ Ret).
exists stop,(upsert_regions R heap base slots);split;[intros b k [P|[-> [_ Above]]];auto|]. split;[exact Grow|split;[exact Incl|]].
apply(xinv_frame X s0 u7);[reflexivity|exact I7].
Qed.
End Qz17b0.

Module Qz17b1.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qz11ae Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.
Import Qz11b3 Qz11b1 Qz66e Qz1797 Qzefe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz17af Qz17b0 Qz11bb.
Theorem storage_lookup_region_origin {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qzc08.table_stride r)key 32 ->
evaluate(write_lookup,s)=(Some(panSem.Return ret),z) ->
exists stop R' r',(forall c k,R' c k ->R c k \/w2n heap<=w2n c) /\(forall c k,instance_segments r' c k ->instance_segments r c k \/w2n heap<=w2n c) /\w2n heap<=w2n stop /\(forall b len,R b len ->R' b len) /\table_address r'=tab /\xgroup_inv X s0 z stop(replace_row rows rec0 r')R' out.
Proof.
intros tab Inv H0 M T K I V Shp Rel Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0 & u2 & E0 & Run2 & ->);cbn[eval]in E0;injection E0 as <-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in *.
assert(F2:state_frame s2=state_frame s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s);[exact F2|exact Inv]).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite local_after_set by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply local_at_set).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)
by(intros k Nm Nl;unfold s2;rewrite local_after_set by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(returning_sequence write_choice write_upsert _ _ _ eq_refl Run2)as(u3 & Choice & Up).
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0062.Qz11ac.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
- (* missing row *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
destruct(evaluate_invariants _ _ _ _ Choice)as(D3 & _ & _ & _ & _ & _ & C3 & _).
assert(T2:has_word s2(strlit "t")tab)by(unfold has_word;rewrite Os2 by discriminate;exact T).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word;rewrite Os2 by discriminate;exact K).
destruct(storage_miss_region_origin X s0 s2 u3 rows rec0 r heap R out key I2 H0 M2 T2 K2 Rel Choice)
as(stop1 & R1 & r1 & ListOrigin & RowOrigin & Grow1 & Incl1 & Addr1 & I3 & Rh & Lu3 & Ou3).
assert(M3:mapped u3)by(split;[rewrite C3;exact(proj1 M2)|rewrite D3;exact(proj2 M2)]).
assert(Iu3:FLOOKUP(locals u3)(strlit "idx")=Some(ValWord idx))by(rewrite Ou3,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals u3)(strlit "new_value")=Some nv)by(rewrite Ou3,Os2 by discriminate;exact V).
destruct(storage_upsert_region_origin X s0 u3 u2(replace_row rows rec0 r1)stop1 R1 out heap idx nv ret I3 M3 Rh Lu3 Iu3 Vu3 Shp Up)as(stop & R' & FinalOrigin & Grow & Incl & I4).
exists stop,R',r1;split;[intros c k S;destruct(FinalOrigin c k S)as[P|P];[exact(ListOrigin c k P)|right;lia]|split;[exact RowOrigin|]]. split;[lia|split;[intros b' len' H;exact(Incl _ _(Incl1 _ _ H))|split;[exact Addr1|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact I4].
- (* existing row: l := m.1 *)
assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))
by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as <-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
set(s3:=set_var(strlit "l")(Val(Word x))s2)in *.
assert(I3:xgroup_inv X s0 s3 heap rows R out)by(apply(xinv_frame X s0 s2);[reflexivity|exact I2]).
assert(M3:mapped s3)by exact M2.
assert(Lu3:FLOOKUP(locals s3)(strlit "l")=Some(ValWord x))by(unfold s3;apply local_at_set).
assert(Iu3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact I).
assert(Vu3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite local_after_set,Os2 by discriminate;exact V).
clearbody s3.
destruct(storage_upsert_region_origin X s0 s3 u2 rows heap R out x idx nv ret I3 M3 Rx Lu3 Iu3 Vu3 Shp Up)as(stop & R' & FinalOrigin & Grow & Incl & I4).
exists stop,R',r;split;[exact FinalOrigin|split;[intros;auto|]]. split;[exact Grow|split;[exact Incl|split;[reflexivity|]]].
apply(xinv_frame X s0 u2);[reflexivity|exact(xreplace_row_self_inv X s0 _ _ _ _ _ rec0 r I4 H0)].
Qed.
End Qz17b1.

Module Qz17b2.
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
Import Qz5 Qz3 Qz1 Qze7 Qz156 Qz4a Qz51 Qz4d Qz1c6 Qz8f Qz50 Qz88a Qz9d Qz64.
Import Qz103d Qzf0 Qz73 Qz1c Qz103e.
Import Qzd4 Qz8c Qz1c5 Qz1c4 Qz362.
Import Qz17c Qz159 Qz4f Qz378 Qz670 Qz1044 Qz10f5 Qz105e Qz112f.
Import Qz1198 Qz119c.
Import Qz119d Qz119e Qz1045 Qz119b.
Import alignment.
Import Qzc08 Qzebc Qzf13 Qz11a8 Qz11a9 Qz11aa Qze9a Qze9f Qzeed Qze96 Qzc06 Qzead Qz151 Qz527.

Import Qz1044 Qz1045 Qz10f4.
Import Qzfe7 Qz10f5 Qz105e Qzfe9 Qz14e Qz150 Qz1048 Qz112a Qz110e Qz6a4.
Import Qz66f Qz675 Qz672 Qz5ad Qz68b Qz683 Qz693 Qz189 Qz5ae.
Import Qz5a4 Qz16b Qz184 Qz10f9 Qze1 Qz5ff Qz1e.
Import Qz62d Qz640 Qz63e Qz115e Qz1199.

Import Qz11ab.

Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz54 Qz50 Qz51 Qz4d.
Import Qz67 Qz1c6 Qzc3 Qzfbb Qz81 Qz378 Qz670 Qz662 Qz682 Qz67c Qz67e Qz158.
Import Qz680 Qz68f Qz676 Qz88a Qz1198 Qz119a Qz119b Qz119c Qz11ac.
Import SourceSemantics.
Import extra.
Import Qz11ab Qzf0 Qz67e Qzfbb Qz1c6 Qz88a Qz67c Qz682.

Import Qz672.
Import Qz11ad.
Import Qzefe Qz64c Qz334 Qz3ab Qzed5 Qzf13.



Import Qz11b0.

Import Qzc Qz10 Qz157 Qz169 Qz167 Qz80 Qz12f Qz14a Qz154 Qz40 Qz152 Qz68.
Import Qzde Qz16a Qz86 Qz155 Qz9e Qz16c Qz16d Qz17e Qz183 Qz186 Qz153 Qz187.
Import Qz188 Qz501 Qz502 Qz7 Qz19 Qz503 Qz52f Qz52d Qz521 Qz530 Qz536.
Import Qz53c Qz535 Qz549 Qz54a Qz52e Qz84 Qzcb Qzfd Qz54b Qz5a1 Qz512 Qz505.
Import Qz528 Qz52c Qz531 Qz51e Qz54c Qz54d Qz54e Qz54f Qz550 Qz55f.
Import Qz554 Qz556 Qz560 Qz558 Qz559 Qz592 Qz585 Qz581 Qz588 Qz596 Qz56c.
Import Qz582 Qz577 Qz572 Qzec4 Qzec5 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qzed8 Qzec3 Qzebf Qzea5 Qzeda Qz5a2 Qzedb Qz513 Qz514 Qz552.
Import Qzed9 Qzedc Qzea4 Qz500 Qz166 Qz14b Qz509 Qz507 Qz165.
Import Qz15a Qz50d Qz50c Qz164 Qz50e Qz515 Qz163 Qz51c Qze9d Qze94 Qze95 Qze9e.
Import Qze97 Qzea2 Qzdf2 Qzd65 Qzc0c Qzd84 Qzea3 Qzea7 Qz2f5 Qzec7.
Import Qzd9b Qzec8 Qzed6 Qzed7 Qzedd Qz5a3 Qz5a6 Qzede Qzed4 Qzedf Qzee0.
Import Qz573 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qzee1 Qzeb2 Qzee2 Qz663 Qz66e Qz11af Qz11a7 Qz58a Qz17f Qz18c.
Import Qz590 Qz591 Qz524 Qzee4 Qz11a6 Qzee3 Qz11a3 Qzeae Qzeb5.
Import Qzea8 Qzeb6 Qzeb7 Qzeb8 Qzeb3 Qzebd Qzee5 Qze99 Qz11a1 Qz11a2.
Import Qz11b1 Qz676 Qz6a5.

Import Qz55 Qz56 Qz42 Qz2ef Qz384 Qz629 Qz74 Qz1c7 Qz600 Qz62f Qz5d5 Qz330.
Import Qz631 Qz630 Qz628 Qze3 Qz632 Qz645 Qz646 Qz647 Qz649 Qz648.
Import Qz64a Qz607 Qz5af Qz64b Qz5b9 Qz64d Qz5b7 Qz653 Qz652 Qz654.
Import Qz659 Qz65a Qz673 Qz674 Qz691 Qz692 Qz679 Qz5ba Qz67a Qz677.
Import Qz6a3.
Import Qz11b2 Qz11ae.

Import Qz11b3.

Import Qz678 Qz68e Qz65b Qz671.
Import Qz11b4.

Import Base.
Import Qz1d0 Qzd1 Qz710 Qz95a Qz103f Qz1040 Qz1041 Qz10f6 Qz5fa Qzbfc Qz10fa Qz8b8.
Import Qze6 Qz10fb Qz10f7 Qz10f8 Qz10fc Qz10fe Qz62a Qz6af Qz2be Qz2b6 Qz82.
Import Qz64e Qz64f Qz318 Qz650 Qz31e Qz31f Qz651 Qz655 Qz3b8 Qz32b.
Import Qz11b5 Qz11b4 Qz11b3 Qz11b2.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qz11b6 Qz2ac Qz10ff Qz1100 Qz1051 Qz1101 Qz17a Qz17b ProtectedGlobal.
Import Qz26 Qz1046 Qz173 Qz3b5 Qz12b.
Import Qz656 Qz67b Qz657 Qz67d Qz627 Qz67f Qz47 Qz681 Qzef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17a7 Qz11b7.
Import Qz11b8 Qz11bc Qz17b1 Qz11bb.
Theorem storage_lookup_accounts_origin {F} X(s0 s3 last:state 64 F)heap1 rows1 R out acc w r slot idx nv ret:
xgroup_inv X s0 s3 heap1 rows1 R out ->accounts_inv s3 heap1 acc rows1 R X ->rows1 w r ->mapped s3 ->
has_word s3(strlit "t")(table_address r) ->has_word s3(strlit "slot")slot ->has_word s3(strlit "idx")idx ->
FLOOKUP(locals s3)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
evaluate(write_lookup,s3)=(Some(panSem.Return ret),last) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n heap1<=w2n c) /\
(forall c k,instance_segments r' c k ->instance_segments r c k \/w2n heap1<=w2n c) /\
w2n heap1<=w2n top /\(forall b len,R b len ->R' b len) /\table_address r'=table_address r /\
xgroup_inv X s0 last top(replace_row rows1 w r') R' out /\ accounts_inv last top acc(replace_row rows1 w r') R' X.
Proof.
intros I3 A3 Hr M3 T3 K3 Id3 V3 Shp QS Rest.
destruct A3 as(Acc3 & Base3 & AS3);destruct(accounts_at_intro _ _ _ _ _ AS3)as(ks & ns & ord & half & AT).
set(Y:=table_segment acc ks ns ord(2*half)24).
assert(W:widen_ok heap1 rows1 R Y).
{ intros c k Seg;destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(C1 & C2 & C3 & Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))). }
pose proof(x_widen X Y s0 s3 heap1 rows1 R out I3 W)as I3'.
pose proof(x_resident_any _ s3 s3 heap1 rows1 R out w r slot I3' Hr
ltac:(intros a Qa;destruct(QS a Qa)as(b0 & n0 & Xb & Ca);exists b0,n0;split;[left;exact Xb|exact Ca]))as Rel.
destruct(storage_lookup_region_origin _ s3 s3 last rows1 w r heap1 R out slot idx nv ret I3' Hr M3 T3 K3 Id3 V3 Shp Rel Rest)
as(stop & R' & r' & Lists & Segs & Le & InclR & Addr & I4).
pose proof I3 as((_ & _ & Fz3) & _).
pose proof I4 as((_ & XS4 & Fz4) & _).
pose proof(x_narrow X Y s0 s3 last stop _ R' out I4 Fz3)as I5.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom4 & _ & Be4 & _).
set(rows2:=replace_row rows1 w r') in *.
assert(AT4:accounts_at last stop acc(prot_regions rows2 R' X)(acc_vals rows2)ks ns ord half).
{ apply(accounts_at_frame s3 last heap1 stop acc _ _ _ _ ks ns ord half AT Le Dom4 Be4).
- intros c k a Seg Ca;exact(Fz4 c k a(or_intror Seg)Ca).
- apply separated_from_parts;intros b0 n0 O c k Seg.
destruct(XS4 c k(or_intror Seg))as(_ & _ & _ & ApR & ApRows).
destruct O as[Rb|[Xb|(rec & q & H & [S'|(-> & ->)])]].
+ exact(ApR b0 n0 Rb).
+ destruct(accounts_at_segments s3 heap1 acc _ _ ks ns ord half Base3 AT c k Seg)as(_ & _ & _ & Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+ exact(proj1(ApRows rec q H)b0 n0 S').
+ exact(proj2(ApRows rec q H)).
- intros v(q & Hq);destruct(classical_dec(v=w))as[->|Ne];[exists r';right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
destruct accounts_key_preserved as(Entries & Good).
pose proof(run_keeps_key(strlit "bal_accounts")after_builder_name Entries(write_lookup,s3)(proj1 M3)write_lookup_keeps_accounts _ _ Rest)as GA.
exists stop,R',r';split;[exact Lists|split;[exact Segs|split;[exact Le|split;[exact InclR|split;[exact Addr|split;[exact I5|]]]]]].
split;[rewrite GA;exact Acc3|split;[exact Base3|exact(accounts_at_elim _ _ _ _ _ _ _ _ _ AT4)]].
Qed.
End Qz17b2.

Module Qz17b3.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz11bc Qz4d Qz11bb Qz11b8 Qz11ae Qzc08.
Import Qz179a.
Import Qz17b1.
Import Qz17b2.
Theorem storage_add_suffix_accounts {F} X(s0 s t:state 64 F)hp rows R out acc ad r slot idx nv ret:
mapped s ->accounts_inv s hp acc rows R X ->xgroup_inv X s0 s hp rows R out ->rows ad r ->has_word s(strlit "ad")ad ->
has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
evaluate(after_ensure,s)=(Some(panSem.Return ret),t) ->
exists top R' r',(forall c k,R' c k ->R c k \/w2n hp<=w2n c) /\
(forall c k,instance_segments r' c k ->instance_segments r c k \/w2n hp<=w2n c) /\
w2n hp<=w2n top /\(forall b len,R b len ->R' b len) /\table_address r'=table_address r /\
xgroup_inv X s0 t top(replace_row rows ad r') R' out /\accounts_inv t top acc(replace_row rows ad r') R' X.
Proof.
intros M AI Inv Hr Ad Slot Index Value Shape Query Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(tv & last & Read & Rest & ->).
pose proof Inv as(((Rows & _) & _ & Frozen) & _);destruct(Rows ad r Hr)as(Field & InDom & _).
cbn[ProofBatch0062.Qz11ac.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite Field in Read;injection Read as <-.
set(u:=set_var(strlit "t")(Val(Word(table_address r)))s)in *.
assert(Iu:xgroup_inv X s0 u hp rows R out)by exact(xinv_frame X s0 s u hp rows R out eq_refl Inv).
assert(T:has_word u(strlit "t")(table_address r))by(unfold u,has_word;apply local_at_set).
assert(K:has_word u(strlit "slot")slot)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Slot).
assert(I:has_word u(strlit "idx")idx)by(unfold u,has_word;rewrite local_after_set by discriminate;exact Index).
assert(V:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(unfold u;rewrite local_after_set by discriminate;exact Value).
assert(Au:accounts_inv u hp acc rows R X)by(change(accounts_inv(state_frame u)hp acc rows R X);exact AI).
destruct(storage_lookup_accounts_origin X s0 u last hp rows R out acc ad r slot idx nv ret Iu Au Hr M T K I V Shape Query Rest)
as(top & R' & r' & Lists & Segs & Grow & Incl & Addr & Post & Acc).
exists top,R',r';split;[exact Lists|split;[exact Segs|split;[exact Grow|split;[exact Incl|split;[exact Addr|]]]]].
split;[apply(xinv_frame X s0 last);[reflexivity|exact Post]|change(accounts_inv(state_frame last)top acc(replace_row rows ad r')R' X);exact Acc].
Qed.
End Qz17b3.

Module Qz17b4.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qz1791 Qz1792 Qz1795 Qz114b Qz1105 Qz114a Qz1101 Qz378 Qz11b8 Qzc08 Qz17c.
Import Qz1796 Qz179b.
Import Qz17a1 Qz17a4.
Import Qz17ad Qz17b3 Qz17ac Qz11ae.
Theorem storage_add_returns_private_group {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial add_body s ->
xgroup_inv X s0 s hp rows R out ->accounts_inv s hp acc rows R X ->catalog_directory s hp acc parts records zones ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
w2n key+20<=dimword 64 ->(forall a,query_words key 20 a ->exists b n,X b n /\contained_word b n a) ->
(forall a,query_words key 20 a ->exists b n,parts b n /\contained_word b n a) ->
(forall a,query_words slot 32 a ->exists b n,X b n /\contained_word b n a) ->
private_storage_apart rows R records zones ->
evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
exists top more rs zs nextregions nextrows,w2n hp<=w2n top /\directory_growth hp parts records zones more rs zs /\catalog_directory t top acc more rs zs /\private_storage_apart nextrows nextregions rs zs /\xgroup_inv X s0 t top nextrows nextregions out /\accounts_inv t top acc nextrows nextregions X.
Proof.
intros M Base Root Inv AI Cat Ad Sl Id V Shape Fit Addr Qc Qs Sites Run.
destruct(storage_add_registered_directory_prefix X initial s0 s t hp rows R out acc key ret parts records zones M Base Root Inv AI Cat Ad Fit Addr Qc Sites Run)
as(u & last & ptr & h & nextrows & more & rs & zs & r & Site & Tail & Exit & Ptr & Row & Member & Origin & Created & Private & Iu & Au & Growth & Dir & Agree & PrefixGrow & Loc).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Mu.
pose proof(ensured_storage_separation X s0 s u hp h rows nextrows R out acc parts records zones more rs zs ptr r Inv Cat Au Row Dir Origin Growth Created Sites)as Disjoint.
assert(K:has_word u(strlit "slot")slot)by(unfold has_word;rewrite Loc by discriminate;exact Sl).
assert(I:has_word u(strlit "idx")idx)by(unfold has_word;rewrite Loc by discriminate;exact Id).
assert(Val:FLOOKUP(locals u)(strlit "new_value")=Some nv)by(rewrite Loc by discriminate;exact V).
destruct(storage_add_suffix_accounts X s0 u last h nextrows R out acc ptr r slot idx nv ret Mu Au Iu Row Ptr K I Val Shape Qs Tail)
as(top & R' & r' & ListOrigin & RowOrigin & Grow & Inc & Same & Final & Accounts).
pose proof(proj2 Final)as(_ & _ & _ & _ & _ & Post & _).
pose proof(proj2 Iu)as(_ & _ & _ & _ & _ & H & Al & Limit).
assert(Keep:forall b len,directory_read_piece u h acc more rs zs b len ->
forall a,contained_word b len a ->memory last a=memory u a).
{ intros b len Piece a Cell;destruct(directory_piece_bounds u h acc more rs zs Dir b len Piece)as(Low & Width & Bound).
destruct(Disjoint b len Piece)as(Diff & Lists).
refine(storage_add_suffix_physical_word X s0 u last h nextrows R out ptr r slot idx nv ret b len a Mu Iu Row Ptr K I Val Shape Qs Low Width Bound Cell Diff _ Tail).
intros c k Only;pose proof(Lists c k Only);unfold contained_word,segment_apart in *;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Be & _).
assert(Name:FLOOKUP(globals last)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts")).
{ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(after_ensure,u)(proj1 Mu) eq_refl _ _ Tail). }
assert(Done:catalog_directory last top acc more rs zs).
{ apply(catalog_directory_piece_frame u last h top acc more more rs zs Dir Mu D Be Post Grow(or_introl eq_refl)Name).
intros b n P a W;exact(Keep b n P a W). }
set(postrows:=replace_row nextrows ptr r').
assert(Separated:private_storage_apart postrows R' rs zs).
{ refine(private_storage_after_update u h acc more rs zs nextrows postrows R R' Dir Private ListOrigin _).
intros p q [(Ne & Old)|(-> & ->)] c k Seg.
- left;exists q;auto.
- destruct(RowOrigin c k Seg)as[Was|Above];[left;exists r;auto|right;assumption]. }
exists top,more,rs,zs,R',postrows;split;[lia|split;[exact Growth|split;[exact(catalog_directory_same_frame last t top acc more rs zs Exit Done)|split;[exact Separated|split]]]].
- apply(xinv_frame X s0 last);[exact Exit|exact Final].
- change(accounts_inv(state_frame t)top acc postrows R' X);rewrite Exit;exact Accounts.
Qed.
End Qz17b4.

Module Qz17b5.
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
Import Qz378 Qz1090 Qz61c Qz1790.
Import Qz1458 Qz1791 Qz1796 Qz1795 Qz11ac Qz11b3 Qz11bf Qz11bc Qz11b8 Qz11b7 Qz11bb Qz11ae Qz119d Qz673 Qz662 Qz15bc Qz1786 Qz1e Qz1136 Qz16af Qz116d.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Local Definition add_names:=Eval vm_compute in grow_preparation 18 [strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qz17c.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member add_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz179c Qz114a Qz1791 Qz1136 Qz11b7.
Import Qz17a5 Qz17a4 Qz1783.
Import Qz17a6 Qz17b4.
Definition storage_scan_ownership {F} X (s:state 64 F) dir out hp (parts:word 64->N->Prop) records zones :=
exists origin registry regions,xgroup_inv X origin s hp registry regions out /\ accounts_inv s hp dir registry regions X /\private_storage_apart registry regions records zones.
End Qz17b5.

Module Qz17b6.
Import Base Classical.
Import words.
Import panSem.
Import Qz1102 Qz68b Qz683 Qz676 Qz184 Qz189 Qz16b Qzd4 Qzebc.
Open Scope N_scope.

Lemma directory_allocated_records {F}(s:state 64 F)hp dir parts(records:word 64->Prop):
builder_index s hp dir 20 24 parts(fun _ p=>records p) ->
owned_terminal_table s dir(n2w 20*n2w 8)%w records.
Proof.
intros[(ks & ns & ord & half & Layout & Head & _) |(_ & Vals)].
- destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(Head 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Small;change(0<w2n i<1)in Small;lia.
- destruct Vals as(ns & nx & Nodes & Next & Values);exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v I Tag Value;exact(Values i v I Tag Value s(fun _ _ _ _ _=>eq_refl)).
Qed.

Theorem directory_index_common_records {F}(s:state 64 F)hp dir parts other (records extra:word 64->Prop):
builder_index s hp dir 20 24 parts(fun _ p=>records p) -> builder_index s hp dir 20 24 other(fun _ p=>extra p) ->
builder_index s hp dir 20 24 parts(fun _ p=>records p /\extra p).
Proof.
intros[Empty|(Live & ns & nx & Ns & Nx & Vals)] More;[now left|right;split;[exact Live|]].
destruct(directory_allocated_records s hp dir other extra More)as(nodes & next & D & E & Added).
destruct D as(_ & D),E as(_ & E);rewrite(proj2 Ns)in D;injection D as <-;rewrite(proj2 Nx)in E;injection E as <-.
exists ns,nx;split;[exact Ns|split;[exact Nx|]].
intros i v I Tag Value u Kept;exact(conj(Vals i v I Tag Value u Kept)(Added i v I Tag Value)).
Qed.
End Qz17b6.

Module Qz17b7.
Import Base Classical.
Import words.
Import panSem.
Import Qz1104 Qz1105 Qz1044 Qzd4 Qz4f Qz111f Qz670 Qz17b6.
Open Scope N_scope.

Definition common_list_zones (az bz:list_zones):list_zones:=
fun ad kind b len=>covers_list_region(az ad kind)b len /\covers_list_region(bz ad kind)b len.
Lemma common_resident_list {F}(s:state 64 F) az bz ad kind:
let off:=account_list_offset kind in let width:=account_list_width kind in
resident_account_list s(az ad kind)ad off width ->resident_account_list s(bz ad kind)ad off width ->
resident_account_list s(common_list_zones az bz ad kind)ad off width.
Proof.
intros off width (l & buf & n & cap & Slot & Vec & Used & Pos & Width & Lo & More & End & Header & Data)
(l' & buf' & n' & cap' & Slot' & Vec' & Used' & Pos' & _ & _ & _ & End' & Header' & Data').
rewrite Slot in Slot';injection Slot' as <-.
pose proof Vec as(V0 & V8 & V16);destruct Vec' as(V0' & _ & V16').
rewrite V0 in V0';injection V0' as <-;rewrite V16 in V16';injection V16' as E.
assert(C:cap<dimword 64 /\cap'<dimword 64)by(pose proof(w2n_lt heap_limit);nia).
rewrite !N.mod_small in E by lia;subst cap'.
exists l,buf,n,cap;split;[exact Slot|split;[exact Vec|split;[exact Used|split;[exact Pos|split;[exact Width|split;[exact Lo|split;[exact More|split;[exact End|split]]]]]]]].
- exists l,24;split;[exact(conj Header Header')|lia].
- exists buf,(cap*width);split;[exact(conj Data Data')|lia].
Qed.

Theorem common_account_list_catalog {F}(s:state 64 F)hp parts other records extra az bz:
account_list_catalog s hp parts records az ->account_list_catalog s hp other extra bz ->
account_list_catalog s hp parts (fun p=>records p /\extra p)(common_list_zones az bz).
Proof.
intros [L R C A P B] [L' R' C' A' P' B'];constructor.
- intros ad [Known Other] k;apply(common_resident_list s az bz ad k (L ad Known k)(L' ad Other k)).
- intros ad [Known _];exact(R ad Known).
- intros ad k b len [Known _] [(v & n & Z & Low & High) _].
destruct(C ad k v n Known Z)as(x & size & Own & Start & End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len [Known _] [Other _] [(v & n & Z & Low & High) _].
destruct(A ad peer k v n Known Other Z);unfold segment_apart;lia.
- intros ad peer k j [Known _] [Other _] Ne b len q size [(v & n & Z & Low & High) _] [(w & m & Q & Start & End) _].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold segment_apart;lia.
- intros ad k b len [Known _] [(v & n & Z & Low & High) _];specialize(B ad k v n Known Z);lia.
Qed.
Theorem common_catalog_directory {F}(s:state 64 F)hp dir parts other records extra az bz:
catalog_directory s hp dir parts records az ->catalog_directory s hp dir other extra bz ->
catalog_directory s hp dir parts(fun p=>records p /\extra p)(common_list_zones az bz).
Proof.
intros(H & Name & Low & Bounds & Index & Lists)(_ & _ & _ & _ & Index' & Lists').
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- exact(directory_index_common_records s hp dir parts other records extra Index Index').
- exact(common_account_list_catalog s hp parts other records extra az bz Lists Lists').
Qed.
End Qz17b7.

Module Qz17b8.
Import Base Classical.
Import words.
Import panSem.
Import Qz17b7 Qz16af Qz1783 Qz17b5 Qz111f Qze97 Qz1147 Qz1180 Qz116d Qz1105 Qz16ac Qz118b Qz114d Qz17a4 Qz670 Qz15bb Qz159 Qzd4 Qz4f.
Open Scope N_scope.

Theorem register_independent_storage_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X out hp privateParts privateRecords privateZones:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
catalog_directory s hp dir privateParts privateRecords privateZones ->
storage_scan_ownership X s dir out hp privateParts privateRecords privateZones ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir out).
Proof.
intros(T & h & parts & records & zones & old & fresh & index & H & Dir & B & Tx & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)
Private (origin & registry & R & Before & Accounts & Own).
pose proof(proj1 Private)as P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
set(rs:=fun p=>records p /\privateRecords p);set(zs:=common_list_zones zones privateZones).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region parts rs zs b k).
{ intros b k (C & A & Z);split;[exact C|split].
- intros p [O _];exact(A p O).
- intros p j q len [O _] [(v & size & Known & Lower & Upper) _];destruct(Z p j v size O Known);unfold segment_apart;lia. }
assert(JoinDir:catalog_directory s h dir parts rs zs)by exact(common_catalog_directory s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:catalog_address_floor dir rs zs floor).
{ destruct Floor as(Low & FloorRecord & Min);split;[exact Low|split;[intros p [O _];exact(FloorRecord p O)|]].
intros p j b k [O _] [(q & len & Known & L & U) _];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:catalog_warm_rows s h parts rs zs msg).
{ destruct Heat as(C & warm & W & Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Live & Tab);split;[exact Live|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:private_storage_apart registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR & PZ);split;[intros p [_ O];exact(PR p O)|].
intros b len(p & j & [_ O] & _ & q & size & Z & Low & High).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold segment_apart;lia. }
split;[exact T|exists h,parts,rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|exists origin,registry,R;auto].
Qed.
End Qz17b8.

Module Qz17b9.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz5c Qz362.
Import Qz1126 Qz1130 Qz103e.
Lemma account_remove_tail_word {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->has_word s(strlit "which")(n2w(account_list_offset k)) ->
has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(removal_tail false,s)=(Some(panSem.Return rv),t) ->forall a,(forall p len,zones ad k p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir A Read Off Width Id Run a0 Away.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (removal_call false) eq_refl) Run)as(u & Step & End).
destruct(returning_local_call s u None (strlit "bal_list_remove_idx")(removal_args false) Step)as(b & ls & sh & v & fin & (vs & Args & Look & Tick) & Call & Frame & Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(account_list_width k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as <-.
destruct(scalar_load_word _ _ _ E)as(l & ->).
destruct(loaded_value_address s _ l E)as(a & Addr & _ & Cell);destruct(addition_inputs s _ _ _ Addr)as(p & delta & P & D & Eq).
rewrite Read in P;injection P as <-;change(eval s(loc "which")=Some(ValWord(n2w(account_list_offset k))))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
assert(Decl:FLOOKUP guest_table(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(resident_slot_at_update s (zones ad k) ad (account_list_offset k)(account_list_width k) l hp
(catalog_lists _ _ _ _ _ Lists ad A k) Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Lists ad k p len A Z))
as(d & n & cap & Order & Before & Old & (p & len & P & PL & PH) & (q & size & Q & QL & QH) & (Words & Used & Cap & WidthPos & Span & Rest)).
destruct Words as(Data & Count & Capacity).
assert(Small:account_list_width k+32<dimword 64 /\ w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;destruct k;cbn [account_list_width] in *;nia).
assert(Diff:a0<>(l+n2w 8)%w).
{ intros Eq;subst a0;specialize(Away p len P);unfold segment_apart in Away;rewrite(frame_slot_offset l 8)in Away by(pose proof(w2n_lt d);lia);lia. }
assert(Outside:w2n a0+8<=w2n d \/ w2n d+n*account_list_width k<=w2n a0).
{ specialize(Away q size Q);unfold segment_apart in Away;nia. }
pose proof(builder_remove_list_frame entry fin l d n (account_list_width k) v (proj1 M) eq_refl eq_refl Data Count WidthPos (proj1 Small)(proj2 Small) Call a0 Diff Outside)as Keep.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn [evaluate_body eval]in End;injection End as _ <-.
change(memory(state_frame u)a0=memory s a0);rewrite Frame;exact Keep.
Qed.
End Qz17b9.

Module Qz17ba.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz362.
Import Qz1172 Qz682 Qz67e Qz680 Qz54 Qz1119.
Import Qz17b9.
Theorem account_remove_change_word {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->has_word s(strlit "addr")key ->
has_word s(strlit "which")(n2w(account_list_offset k)) ->has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->forall a,(forall ad p len,records ad ->zones ad k p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros M Dir Key Off Width Id Run a0 Away;pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (removal_lookup false)s) Run)
as(vs & b & ls & rt & val & z & last & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [removal_table removal_key extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[->|(st & v & Site & LoadedValue & ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-.
change(memory(state_frame t)a0=memory(state_frame s)a0);rewrite Exit;change(memory(state_frame z)a0=memory(state_frame s)a0);now rewrite Fr.
- destruct(scalar_load_word _ _ _ LoadedValue)as(ad & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(removal_tail false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(builder_index_values s hp tab 20 24 segments(fun _ p=>records p) Index)as(Layout & Values).
pose proof(outer_hit_owned get z tab key ad records (proj1 M) eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(memory(state_frame t)a0=memory s a0);rewrite Exit.
transitivity(memory entry a0);[|change(memory(state_frame z)a0=memory(state_frame s)a0);now rewrite Fr].
refine(account_remove_tail_word entry last hp tab segments records zones k ad idx rv (path_mapped _ _ _ _ M At)
(catalog_directory_same_frame s entry hp tab segments records zones Fr Dir) A _ _ _ _ Tail a0 (fun p len Z=>Away ad p len A Z)).
+ cbn [eval loc];rewrite Row;reflexivity.
+ unfold has_word;rewrite Local by discriminate;exact Off.
+ unfold has_word;rewrite Local by discriminate;exact Width.
+ unfold has_word;rewrite Local by discriminate;exact Id.
Qed.
End Qz17ba.

Module Qz17bb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11ab Qz11b3 Qz11b7 Qz11b8 Qz11ae Qz119d Qz11bd Qz11bf Qz159 Qz675 Qz672 Qz4f Qz670 Qz378 Qzc08 Qz1105 Qz17a4 Qz17b5 Qzd4 Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Theorem storage_index_ownership_transfer {F} X Y(origin s t:state 64 F)hp top rows R out dir ks ns ord half parts records zones:
xgroup_inv X origin s hp rows R out ->private_storage_apart rows R records zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->sourceBase<=w2n dir ->
accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b n a,prot_regions rows R (fun _ _=>False)b n ->contained_word b n a ->memory t a=memory s a) ->
(forall b n a,table_segment dir ks ns ord (2*half)24 b n ->contained_word b n a ->memory t a=memory s a) ->
x_separated Y top rows R ->
separated_segments (prot_regions rows R Y) dir 24 ks ns ord(2*half) ->
storage_scan_ownership Y t dir out top parts records zones.
Proof.
intros ((G & _ & _) & Reg) Private Acc Low AT H Al Span Dom Byte Name Keep Table Sep DirSep.
assert(Empty:xgroup_state (fun _ _=>False) s s hp rows R).
{ split;[exact G|split;intros b n Bad;contradiction]. }
pose proof(xgroup_prot_frame (fun _ _=>False) s s t hp top rows R Empty (proj1 Span)Dom Byte Keep)as After.
exists t,rows,R;split;[split|split;[|exact Private]].
- split;[exact(proj1 After)|split;[exact Sep|intros b n a O W;reflexivity]].
- apply(regions_kept s t hp top R out Reg H Al Span);intros b n a L C;exact(Keep b n a(or_introl L)C).
- split;[rewrite Name;exact Acc|split;[exact Low|]];apply(accounts_at_elim t top dir _ _ ks ns ord half).
exact(accounts_at_frame s t hp top dir _ _ _ _ ks ns ord half AT (proj1 Span) Dom Byte Table DirSep(fun _ V=>V)).
Qed.
End Qz17bb.

Module Qz17bc.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz362.
Import Qz1172 Qz682 Qz67e Qz680 Qz54 Qz1119.
Import Qz17b9.
Import Qz17ba Qz17a8 Qz17bb Qz17b5 Qz17a4 Qz11b8 Qz11b7.
Import Qz11b3 Qz11ae Qzc08 Qz103e Qz378 Qz1173.
Import Qz17b6 Qz11b4 Qz672 Qz683.
Theorem catalog_backed_storage_registry {F} X(origin s:state 64 F)hp dir registry R out parts records zones:
xgroup_inv X origin s hp registry R out ->accounts_inv s hp dir registry R X ->
private_storage_apart registry R records zones ->catalog_directory s hp dir parts records zones ->
let kept:=fun rec r=>registry rec r /\records rec in
xgroup_inv X origin s hp kept R out /\ accounts_inv s hp dir kept R X /\private_storage_apart kept R records zones.
Proof.
intros ((Group & Sep & Frozen) & Regions) (Name & Base & Accounts) Private (_ & _ & _ & _ & Index & Lists) kept.
assert(Sub:forall b n,prot_regions kept R X b n ->prot_regions registry R X b n).
{ intros b n [L|[L|(rec & r & (Row & Member) & Layout)]];[now left|right;now left|right;right;exists rec,r;auto]. }
split.
- split;[split|exact Regions].
+ destruct Group as(Each & Pair);split;[intros rec r (Row & _);exact(Each rec r Row)|intros rec r ptr q (Row & _) (Other & _);exact(Pair rec r ptr q Row Other)].
+ split;[|exact Frozen]. intros b n Xb;destruct(Sep b n Xb)as(Floor & Width & End & Ap & Rows).
split;[exact Floor|split;[exact Width|split;[exact End|split;[exact Ap|]]]];intros rec r (Row & _);exact(Rows rec r Row).
- split;[split;[exact Name|split;[exact Base|]]|].
+ destruct(accounts_at_intro s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
destruct AT as[(Ly & H & Empty & Min & K & Nn & O & End & S)|
(pos & next & S & Ready & Nx & Eq & Min & K & Nn & O & End & nodes & last & Ns & Last & Vals)].
* left;do 8(split;[assumption|]);intros b n B;exact(S b n (Sub b n B)).
* right;exists pos,next;split;[intros b n B;exact(S b n(Sub b n B))|].
do 8(split;[assumption|]).
destruct(directory_allocated_records s hp dir parts records Index)as(nodes' & last' & N' & L' & Alloc).
destruct N' as(_ & N'),L' as(_ & L');rewrite(proj2 Ns)in N';injection N' as <-;rewrite(proj2 Last)in L';injection L' as <-.
exists nodes,last;split;[exact Ns|split;[exact Last|]].
intros i v I Tag Value;destruct(Vals i v I Tag Value)as(r & Row);exists r;exact(conj Row(Alloc i v I Tag Value)).
+ intros c k [List|(rec & r & (Row & _) & Seg)];apply(Private c k);[now left|right;exists rec,r;auto].
Qed.
End Qz17bc.

Module Qz17bd.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz362.
Import Qz1172 Qz682 Qz67e Qz680 Qz54 Qz1119.
Import Qz17b9.
Import Qz17ba Qz17a8 Qz17bb Qz17b5 Qz17a4 Qz11b8 Qz11b7.
Import Qz11b3 Qz11ae Qzc08 Qz103e Qz378 Qz1173.
Import Qz17bc Qz1136 Qz1103 Qz114a Qz1149 Qzebc.
Theorem account_list_update_storage {F} X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:
storage_scan_ownership X s dir out hp parts records zones ->catalog_directory s hp dir parts records zones ->
catalog_directory t top dir more rs zs ->directory_growth hp parts records zones more rs zs ->
aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->records ad ->
(forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->segment_apart a 8 p len) ->memory t a=memory s a) ->
storage_scan_ownership X t dir out top more rs zs.
Proof.
intros(origin & rows & R & Before & AI & Private) Dir Final (_ & GrowRecords & GrowZones) Al Span Dom Byte Rec Keep.
destruct(catalog_backed_storage_registry X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group & (Name & Base & Accounts) & Apart).
set(registry:=fun rec r=>rows rec r /\records rec)in *.
destruct(accounts_at_intro s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
assert(Below:forall b n,prot_regions registry R (fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n [L|[[]|(rec & r & Member & Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group)) rec r Member)as(_ & _ & (_ & Ready & _) & _ & _ & End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(row_segment_bounds s hp r b n Ready S)))|exact End]. }
assert(NewApart:private_storage_apart registry R rs zs).
{ intros b n S;pose proof(Apart b n S)as(OldR & OldZ).
assert(B:w2n b+n<=w2n hp)by(apply Below;destruct S as[L|(p & r & M & T)];[now left|right;right;exists p,r;auto]).
split;[intros p P;destruct(GrowRecords p P);[apply OldR;assumption|right;lia]|intros p len P;destruct(GrowZones p len P);[apply OldZ;assumption|right;lia]]. }
refine(storage_index_ownership_transfer X X origin s t hp top registry R out dir ks ns ord half more rs zs Group NewApart Name Base AT (proj1 Final) Al Span Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final))) _ _ _ _).
- intros b len a Phys Cell;apply Keep;[specialize(Below b len Phys);unfold contained_word in Cell;lia|].
intros p size Zone;assert(Seg:segment_apart p size b len).
{ destruct Phys as[Region|[[]|(rec & r & Member & [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region)) p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table))))) p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Dir))))) rec ad kind p size (proj2 Member) Rec Zone)as A;unfold segment_apart in *;lia. }
unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len a Seg Cell;apply Keep.
+ destruct(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Seg)as(keys & nodes & order & pos & cap & Ly & End & _ & _ & _ & Piece).
pose proof(Qz1103.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold contained_word in Cell;lia.
+ intros p size Zone;pose proof(account_table_apart_catalog_zone s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz17bd.

Module Qz17be.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz5c Qz362.
Import Qz1126 Qz1130 Qz103e.
Import Qz1122 Qz113e Qz1110.
Lemma account_list_frame_word {F}(s:state 64 F)hp parts records zones ad k l a:
account_list_catalog s hp parts records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->segment_apart a 8 p len) ->
exists d n cap,builder_list_layout s l d hp n cap (account_list_width k)(word_points_to a(memory s a)).
Proof.
intros Cat Rec Cell Old Away.
destruct(resident_slot_at_update s (zones ad k) ad (account_list_offset k)(account_list_width k) l hp
(catalog_lists _ _ _ _ _ Cat ad Rec k) Cell ltac:(destruct k;cbn;lia) (fun p len Z=>catalog_limit _ _ _ _ _ Cat ad k p len Rec Z))
as(d & n & cap & Order & Before & Bound & (p & len & P & PL & PH) & (q & size & Q & QL & QH) & (Words & Used & Cap & Width & Span & Rest)).
exists d,n,cap;do 5(split;[assumption|]);intros x Own;change(x=a)in Own;subst x;split;[exact Old|split].
- destruct(Away q size Q);unfold outside_bytes;[left|right];lia.
- intros off In Eq;assert(Small:off<=16)by(destruct In as[<-|[<-|[<-|[]]]];lia).
change(a=(l+n2w off)%w)in Eq;specialize(Away p len P);rewrite Eq in Away;unfold segment_apart in Away;rewrite frame_slot_offset in Away by(pose proof(w2n_lt d);lia);lia.
Qed.
Theorem account_row_word {F}kind(s t:state 64 F)hp tab parts records zones ad k l idx rv:
catalog_directory s hp tab parts records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad k p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros (H & Name & Floor & Bounds & Index & Cat) Rec Slot W M Hi Arg Id V Run a Old Away.
destruct(account_list_frame_word s hp parts records zones ad k l a Cat Rec Slot Old Away)as(d & n & cap & Layout).
rewrite <- W in Layout;exact(concrete_builder_row_frame kind s t l d hp n cap _ idx rv M H Hi Arg Id V Layout Run a eq_refl).
Qed.
Theorem account_nonce_word {F}(s t:state 64 F)hp tab parts records zones ad l idx val rv:
catalog_directory s hp tab parts records zones ->records ad ->gas_cell s ad 24=Word l ->mapped s ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a+8<=w2n hp ->(forall p len,zones ad NonceList p len ->segment_apart a 8 p len) ->memory t a=memory s a.
Proof.
intros(H & Name & Floor & Bounds & Index & Cat) Rec Slot M Hi Local Id V Run a Old Away.
destruct(account_list_frame_word s hp parts records zones ad NonceList l a Cat Rec Slot Old Away)as(d & n & cap & Layout).
exact(nonce_count_frame s t hp l idx val rv d n cap _ M H Hi Local Id V Layout Run a eq_refl).
Qed.
End Qz17be.

Module Qz17bf.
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
Import Qz11ac Qz11b3 Qz11b7 Qz1 Qz119d Qz18 Qz2ac Qz3b5 Qz54 Qz5 Qz3 Qz81 Qze1 Qze3 Qz662 Qz670 Qz4f Qz159 Qz44a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1170 Qz1144 Qz1102 Qz1136 Qz111f Qz107e Qz1e Qzbfc.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0062.Qz11ac.loc "ad";Const(n2w 0)]))write_lookup).
Import Qzc08 Qzd4 Qz17a0 Qz179f.
Import Qz17ab Qz17ac Qz17a4.
Import Qz17b5.
Import Qz17a9.
Theorem ensure_account_storage_ownership {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial (function_body guestFn_bal_ensure_account) s ->
storage_scan_ownership X s acc out hp segments records zones ->catalog_directory s hp acc segments records zones ->
has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b n,segments b n /\contained_word b n a) ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists top more rs zs,storage_scan_ownership X t acc out top more rs zs /\ catalog_directory t top acc more rs zs /\
rs ptr /\directory_growth hp segments records zones more rs zs /\builder_segments_agree s t segments /\w2n hp<=w2n top.
Proof.
intros M Base Root (origin & rows & R & Inv & AI & Apart) Cat Key Fit QC Run.
destruct(storage_ensure_account_physical_key X origin s t hp rows R out acc key ptr Inv AI (path_mapped _ _ _ _ M Root) Key (catalog_physical_account_query s hp acc segments records zones key Cat QC) Fit Run)as(top & nextrows & Class & Le & Inc & Selected & Ig & Ag).
pose proof(proj2 Inv)as(_ & _ & _ & _ & _ & H & Al & Limit).
destruct(catalog_directory_ensure_private initial s t hp acc segments records zones key ptr M Base Root Cat Al Limit Key QC Fit Run)
as(stop & more & rs & zs & AS & Span & Rec & Ext & Agree & Growth & Private & Final).
pose proof(proj1 Final)as Ptr;pose proof(proj2 Ig)as(_ & _ & _ & _ & _ & Ph & _);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
exists stop,more,rs,zs;split;[exists origin,nextrows,R|];repeat (split;[assumption|]).
exact(private_storage_after_ensure X origin s t hp stop rows nextrows R out acc segments records zones more rs zs ptr Inv Cat Final Growth Private Class Apart).
exact Le.
Qed.
End Qz17bf.

Module Qz17c0.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1103 Qz1107 Qz1102 Qz1108 Qz1e Qz662 Qz670.
Import Qz2ac Qz1109 Qz110a.
Import Qz1115 Qz1117 Qz1104 Qz1118 Qz1119 Qz16.
Import Qz111f Qz1135 Qz1120 Qz1142.
Import Qz1143.
Import Qz1170 Qz1144 Qzbfc Qze7 Qz150.
Import Qz1136.
Lemma bound_account_scalar {F}(s t mid:state 64 F) q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qz17bf Qz17b5 Qz11b3 Qz11ae Qz11b7 Qzc08.
Lemma storage_ownership_same_frame {F} X(s t:state 64 F)hp tab out parts records zones:
state_frame t=state_frame s ->storage_scan_ownership X s tab out hp parts records zones ->
storage_scan_ownership X t tab out hp parts records zones.
Proof.
intros Frame(origin & rows & R & Group & Accounts & Private);exists origin,rows,R.
split;[exact(xinv_frame X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(accounts_inv(state_frame t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Theorem storage_after_account_binding {F}(start s t:state 64 F) q hp tab segments records zones key rv X out:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached Qz1e.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word caller(strlit "ad")ptr /\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\directory_growth hp segments records zones more rs zs /\catalog_directory caller stop tab more rs zs /\storage_scan_ownership X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs & b & ls & rt & val & mid & last & Args & Look & At & Call & Post & Tail & Exit & Tick).
destruct(bound_account_scalar s t mid q (strlit "ad") vs b ls rt val rv Args Look Call Run)as(ptr & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:catalog_directory entry hp tab segments records zones)by(exact(catalog_directory_same_frame s entry hp tab segments records zones eq_refl Dir)).
destruct(ensure_account_storage_ownership X start entry mid hp out tab key ptr segments records zones M Base At
(storage_ownership_same_frame X s entry hp tab out segments records zones eq_refl Storage) D eq_refl Fit Query Call)
as(stop & more & rs & zs & NextStorage & After & Member & Progress & Agree & Le).
pose proof NextStorage as(org & rr & regions & G & _).
pose proof(proj2 G)as(_ & _ & _ & _ & _ & H & Align & Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply bind_same|split]]]].
- intros x N;unfold caller;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj (conj Le Hi)(conj Member(conj Progress(conj(catalog_directory_same_frame mid caller stop tab more rs zs eq_refl After)(storage_ownership_same_frame X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qz17c0.

Module Qz17c1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz76 Qz334 Qz3ab Qz335.
Import Qz64c Qz1110 Qz1089.
Definition account_vector_heap_helpers:=map strlit ["memcpy";"lst_push";"lst_upsert_idx"].
Definition account_vector_heap_calls:=fold_left add_arena_routine account_vector_heap_helpers allocator_only.
Lemma account_row_alignment {F}kind:@credit_effect aligned_heap_global F(row_update kind).
Proof.
refine(credit_check_sound _ unrelated_heap_alignment account_vector_heap_calls _ _ _).
- exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) account_vector_heap_helpers allocator_only allocator_aligned_heap).
- destruct kind;vm_compute;reflexivity.
Qed.
Lemma account_nonce_alignment {F}:@credit_effect aligned_heap_global F nonce_count_entry.
Proof.
refine(credit_check_sound _ unrelated_heap_alignment account_vector_heap_calls _ _ _).
- exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) account_vector_heap_helpers allocator_only allocator_aligned_heap).
- vm_compute;reflexivity.
Qed.
End Qz17c1.

Module Qz17c2.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1171 Qz2ac Qz662 Qze7 Qz362 Qz1c5 Qzbfc.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import Qz1136.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:
account_row_pair kind k ->has_word s(strlit "ad")ptr ->evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists l,eval s(row_list kind)=Some(ValWord l) /\gas_cell s ptr(account_list_offset k)=Word l.
Proof.
intros Pair Ad Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & mid & last & Args & Rest).
change(extra.OPT_MMAP(eval s)[row_list kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(row_list kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(scalar_load_word _ _ _ E)as(l & ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(local_field_pointer s _ _ l E)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-;exact Cell.
Qed.
Import Qz17bd Qz17be Qz17c0 Qz17c1 Qz17b5 Qz11b3 Qz64c.
Theorem storage_account_row_function {F}kind k(start s t:state 64 F) hp tab segments records zones key idx rv X out:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body(row_function kind))s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->row_values kind s ->evaluate(function_body(row_function kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs /\storage_scan_ownership X t tab out stop more rs zs.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run.
assert(Body:function_body(row_function kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](row_update kind))by(destruct Pair as[(-> & _)|(-> & _)];reflexivity).
rewrite Body in At,Run.
destruct(storage_after_account_binding start s t (row_update kind) hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next & SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l & Arg & Cell).
assert(Id:has_word caller(strlit "idx")idx)by(unfold has_word;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> & _)|(-> & _)].
- destruct V as(w & Val & Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c & len & C & L);exists c,len;unfold has_word;rewrite !Locals by discriminate;auto. }
destruct(catalog_directory_row kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow) Arg Id Values Tail)as(stop & more & fresh & Room & Second & End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(account_row_alignment kind caller last _ Ms (ex_intro _ mid(conj(proj1 Next)Align)) Tail Logic.I)as(h & PH & AH).
assert(P:heap_ptr_at last stop)by exact(proj1 End);unfold heap_ptr_at in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof(account_list_update_storage X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member
(account_row_word kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity) Ms (proj2 Grow) Arg Id Values Tail))as After.
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(catalog_directory_same_frame last t stop tab more rs fresh Exit End)|exact(storage_ownership_same_frame X last t stop tab out more rs fresh Exit After)].
Qed.
End Qz17c2.

Module Qz17c3.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1171 Qz2ac Qz662 Qze7 Qz362 Qz1c5 Qzbfc.
Import Qz150 Qz1089 Qze0.
Import Qz1136.
Import Qz17bd Qz17be Qz17c0 Qz17c1 Qz17b5 Qz11b3 Qz64c.
Theorem storage_nonce_function {F}(start s t:state 64 F) hp tab segments records zones key idx val rv X out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_add_nonce_change)s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs /\storage_scan_ownership X t tab out stop more rs zs.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run.
destruct(storage_after_account_binding start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next & SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & Read & Rest & ->);destruct(scalar_load_word _ _ _ Read)as(l & ->).
destruct(local_field_pointer caller _ _ l Read)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in * end.
assert(Same:state_frame scan=state_frame caller)by reflexivity.
assert(D:catalog_directory scan mid tab seg rs zs)by(exact(catalog_directory_same_frame caller scan mid tab seg rs zs Same Next)).
assert(Id:has_word scan(strlit "idx")idx /\has_word scan(strlit "new_nonce")val).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(catalog_directory_nonce scan u mid tab seg rs zs ptr l idx val rv D Member Cell (path_mapped _ _ _ _ M Here)(proj2 Grow)(bind_same _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop & more & fresh & Room & Second & End).
pose proof(storage_ownership_same_frame X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(account_nonce_alignment scan u _ Ms (ex_intro _ mid(conj(proj1 D)Align)) Rest Logic.I)as(h & PH & AH).
assert(P:heap_ptr_at u stop)by exact(proj1 End);unfold heap_ptr_at in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
pose proof(account_list_update_storage X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member
(account_nonce_word scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms (proj2 Grow)(bind_same _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:state_frame t=state_frame u)by(rewrite Exit;reflexivity).
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]].
split;[exact(catalog_directory_same_frame u t stop tab more rs fresh Frame End)|exact(storage_ownership_same_frame X u t stop tab out more rs fresh Frame After)].
Qed.
End Qz17c3.

Module Qz17c4.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz362.
Import Qz1172 Qz682 Qz67e Qz680 Qz54 Qz1119.
Import Qz17b9.
Import Qz17ba Qz17a8 Qz17bb Qz17b5 Qz17a4 Qz11b8 Qz11b7.
Import Qz11b3 Qz11ae Qzc08 Qz103e Qz378 Qz1173.
Theorem account_remove_storage_ownership {F} X(origin s t:state 64 F)hp dir registry R out parts records zones k key idx rv:
xgroup_inv X origin s hp registry R out ->accounts_inv s hp dir registry R X ->
private_storage_apart registry R records zones ->(forall rec r,registry rec r ->records rec) ->
mapped s ->catalog_directory s hp dir parts records zones ->has_word s(strlit "addr")key ->
has_word s(strlit "which")(n2w(account_list_offset k)) ->has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
catalog_directory t hp dir parts records zones /\storage_scan_ownership X t dir out hp parts records zones.
Proof.
intros Group (Name & Base & Accounts) Private Back M Dir Key Off Width Id Run.
pose proof(catalog_remove_function s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
split;[exact Final|].
destruct(accounts_at_intro s hp dir _ _ Accounts)as(ks & ns & ord & half & AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & H & Al & Lim).
refine(storage_index_ownership_transfer X X origin s t hp hp registry R out dir ks ns ord half parts records zones Group Private Name Base AT (proj1 Final) Al ltac:(lia) Dom Byte ltac:(rewrite Name;exact(proj1(proj2 Final))) _ _ (proj1(proj2(proj1 Group))) _).
- intros b len a Phys Cell;apply(account_remove_change_word s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:segment_apart p size b len).
{ destruct Phys as[Region|[[]|(rec & r & Member & [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region)) p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table))))) p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Dir))))) rec ad k p size (Back rec r Member) Rec Zone)as A.
unfold segment_apart in *;lia. }
unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len a Seg Cell;apply(account_remove_change_word s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(account_table_apart_catalog_zone s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold contained_word in Cell;unfold segment_apart in *;lia.
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz17c4.

Module Qz17c5.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff.
Import Qz1171 Qz2ac Qz662 Qze7 Qz1c5 Qzbfc.
Import Qz1144 Qz115e Qz115d Qz503 Qzde Qz679 Qz8f Qze3 Qz313 Qz362.
Import Qz1172 Qz682 Qz67e Qz680 Qz54 Qz1119.
Import Qz17b9.
Import Qz17ba Qz17a8 Qz17bb Qz17b5 Qz17a4 Qz11b8 Qz11b7.
Import Qz11b3 Qz11ae Qzc08 Qz103e Qz378 Qz1173.
Import Qz17c4 Qz17bc.
Theorem account_remove_preserves_storage {F} X(s t:state 64 F)hp dir out parts records zones k key idx rv:
storage_scan_ownership X s dir out hp parts records zones ->mapped s ->catalog_directory s hp dir parts records zones ->
has_word s(strlit "addr")key ->has_word s(strlit "which")(n2w(account_list_offset k)) ->
has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->
catalog_directory t hp dir parts records zones /\storage_scan_ownership X t dir out hp parts records zones.
Proof.
intros(origin & rows & R & Group & Accounts & Private) M Dir K O W I Run.
destruct(catalog_backed_storage_registry X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G & A & P).
exact(account_remove_storage_ownership X origin s t hp dir (fun rec r=>rows rec r /\records rec) R out parts records zones k key idx rv G A P (fun rec r E=>proj2 E) M Dir K O W I Run).
Qed.
End Qz17c5.

Module Qz17c6.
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
Import Qz10f8 Qz10fb Qz10fc.

Import Qz10fd Qz682.
Import Qz693 Qz1101 Qz10fe Qze3 Qz10ff Qz1051 Qz17c.
Local Opaque guestAst.
Import Qz1102 Qz10fb Qz10f6 Qz670.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104 Qz1105.
Import Qz1106 Qz111e.
Import Qz111f.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1171 Qz2ac Qz662 Qze7 Qz362 Qz1c5 Qzbfc.
Import Qz1173 Qz1174 Qz1175 Qz1136 Qz1177 Qze1 Qz5ff Qz10bd Qz1168.
Import Qz17c2 Qz17c3 Qz17c5 Qz17b5 Qz11b3.
Theorem storage_vector_function {F}(start before s t:state 64 F) cmd hp tab segments records zones rv X out:
List.In cmd vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call before ->
reached system_incorporate_call before cmd s ->storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
(forall key,has_word s(strlit "addr")key ->(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs /\storage_scan_ownership X t tab out stop more rs zs.
Proof.
intros Choices M Base Start At Storage Dir Query Run.
pose proof(path_code _ _ (proj1 M) _ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(storage_account_row_function BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out (or_introl(conj eq_refl eq_refl)) M Base Enter Storage Dir K Q Fit I V Run).
- destruct(vector_nonce_parameters before s C At)as(key & idx & v & K & I & V);destruct(Query key K)as(Q & Fit).
exact(storage_nonce_function start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run).
- destruct(vector_code_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(storage_account_row_function CodeRow CodeList start s t hp tab segments records zones key idx rv X out (or_intror(conj eq_refl eq_refl)) M Base Enter Storage Dir K Q Fit I V Run).
- destruct(vector_remove_parameters before s C At)as(key & idx & K & I).
destruct(account_change_field before s C At)as(off & width & Shape & O & W).
pose proof Storage as(org & rr & reg & Group & _);pose proof(proj2 Group)as(_ & _ & _ & _ & _ & H & Al & High).
exists hp,segments,records,zones;split;[lia|split;[apply directory_growth_refl|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(account_remove_preserves_storage X s t hp tab out segments records zones BalanceList key idx rv)|apply(account_remove_preserves_storage X s t hp tab out segments records zones NonceList key idx rv)|apply(account_remove_preserves_storage X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qz17c6.

Module Qz17c7.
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
Import Qz15b1 Qz1396 Qz8c5 Qzc0c Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz1783 Qz17b5 Qz17b8 Qz17c6.
Import Qz6a5 Qzd60 Qze99 Qzf0d Qz15ba.
Theorem account_vector_retains_transaction_row {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
forall spec,List.In spec tx_rows ->forall h r,heap_ptr_at u h ->reusable_instance_ready u h r ->gas_cell u tx(record_offset spec)=Word(table_address r) ->
forall top q,heap_ptr_at z top ->reusable_instance_ready z top q ->gas_cell z tx(record_offset spec)=Word(table_address q) ->q=r.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
intros spec Member h r Ph R Slot top q Pt Q SlotT.
destruct(row_binding_member u tx _ _ spec T Member)as(xs & row & ys & Eq & Bind & W & Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ident:r=row)by(apply(reusable_address_unique u h hp r row R(proj1(proj1 G row InR)));pose proof(proj2 Bind)as Fd;change(gas_cell u tx(record_offset spec)=Word(table_address row))in Fd;congruence).
subst row.
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build (reached_trans _ _ _ _ _ _ Scan At) Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(runtime_group_data_frame u z hp stop _ _ G (proj1 Grow) Dom Byte (fun item base size a I S=>Keep base size a(Sep item I base size S)))as Final.
apply(reusable_address_unique z top stop q r Q(proj1(proj1 Final r InR))).
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in Member;repeat destruct Member as[<-|Member];cbn;try lia;contradiction).
assert(Fd:gas_cell z tx(record_offset spec)=gas_cell u tx(record_offset spec)).
{ unfold gas_cell;apply(Keep tx 72);[exact(proj1(proj2 Regions))|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
congruence.
Qed.
End Qz17c7.

Module Qz17c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Theorem code_set_scan_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
(exists holder tab key,field_table_entry s transaction_code holder tab key) ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros base owns Entry M Tables Run.
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct Entry as(holder & tab & key & Owner & _ & Field & T & K & V).
change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord holder))in Owner;rewrite Ts in Owner;injection Owner as <-.
set(spec:=Build_record_table 40 52 56 8).
assert(InSpec:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Fresh InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
change(gas_cell s tx 40=Word tab)in Field;change(gas_cell s tx 40=Word(table_address q))in Slot;rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(reusable_set_segment s t hp q key (n2w 1) rv Ready H Max M T K V Run b len a L W Hi(proj1(apart_as_segments _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff;set(peer:=Build_record_table 16 20 24 32).
assert(InP:List.In peer tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(gas_cell s tx 16=Word(table_address r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
pose proof(runtime_transaction_rows_apart s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp spec peer q r R H InSpec InP ltac:(discriminate) Slot Ready Other Good)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:instance_segments r (table_address r)88)by(left;auto).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold gas_cell;eapply(reusable_set_segment s t hp q key (n2w 1) rv Ready H Max M T K V Run (table_address r)88 _ Low Len Hi (proj1(apart_as_segments _ _)Apart _ _ Seg)).
unfold contained_word;assert(off+8<=88)by(cbn in InOff;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz17c8.

Module Qz17c9.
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

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1787 Qz1395.
Definition strong_transaction_target {F}(s:state 64 F)spec dst:=
List.In (record_offset spec)[8;24;40;56] \/
forall hp row,heap_ptr_at s hp ->table_address row=dst ->
reusable_instance_ready s hp row ->instance_ready s hp row.

Theorem bound_transaction_ready_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->
gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & _ & CatalogT & _ & Strong & _) Tin Supported D Fit Query ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:instance_ready s hp target).
{ destruct Supported as[Offset|AtTarget];[|apply AtTarget;congruence].
destruct(lookup_mixed_catalog_row s tx _ _ spec CatalogT Tin)as(q & I & (_ & Slot) & _).
pose proof(Strong q(in_or_app _ _ _(or_intror I))(or_intror(ex_intro _ (record_offset spec)(conj Offset Slot))))as Ready.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Ready)Rt);congruence).
now subst q. }
assert(Q:forall x,query_words key(table_bytes target)x ->exists b len,other_segments owns(front++tail)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp owns front target tail key value ret M ltac:(congruence) Key Val ND Bounds Q ltac:(congruence) Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem bound_transaction_owned_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->List.In (record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros Bs Tx Fence Map Runtime Cat In Offset;apply (bound_transaction_ready_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence Map Runtime Cat In (or_introl Offset)). Qed.
End Qz17c9.

Module Qz17ca.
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
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz177f Qz15bc.
Theorem registered_transaction_published_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\instance_ready t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_ready_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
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
assert(Rdy:instance_ready s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _ (record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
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
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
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

Theorem registered_transaction_ready_set_mode (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(registered_transaction_published_set track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.

Theorem registered_transaction_owned_set_mode (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply (registered_transaction_ready_set_mode track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In (or_introl Offset)). Qed.

Theorem registered_transaction_owned_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. apply (registered_transaction_owned_set_mode true). Qed.


Theorem registered_transaction_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,regular b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(registered_transaction_owned_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns (fun _ _ H=>H) M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C).
Qed.
End Qz17ca.

Module Qz17cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Theorem code_lookup_registered_scan_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros base owns key M Sk (Before & After) Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->
registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(registered_scan_scratch_frame u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B);intros a _;now rewrite Mem. }
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte).
- pose proof(registered_scan_scratch_frame s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(registered_scan_tables_frame u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,query_words key(record_key_size spec)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx b len /\contained_word b len a).
{ intros a (j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address key 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(registered_transaction_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec (table_address q) key (n2w 1) r Me Ie Member ltac:(cbn;tauto) Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia) Query Tab Key Val Ev)as Done.
pose proof(registered_scan_tables_frame fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte).
Qed.
End Qz17cb.

Module Qz17cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Theorem code_lookup_physical_frame {F}(s t:state 64 F)hp tx key r rv:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 40(table_address r) ->reusable_instance_ready s hp r ->
(forall b n,instance_segments r b n ->segment_apart key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n key 52 ->
(forall c k,instance_segments r c k ->segment_apart b n c k) ->contained_word b n a ->memory t a=memory s a.
Proof.
intros M H Al Hi Sk Gap Fit Ts (Domain & Slot) Ready Sep Run.
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- pose proof(f_equal snd Same:globals t=globals s)as Gl;split;[exists hp;split;[unfold heap_ptr_at;now rewrite Gl|auto with *]|split;[now rewrite Gl|]];intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:leaf_table_slot u tx 40(table_address r)).
{ split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Slot|right;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(returning_mark_read u mid 40 "k" tx (table_address r) key (proj1 Mu) ltac:(now rewrite G) SlotU K Mark)
as(en & fin & ret & Tab & Key & Val & Entry & Ev & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(P:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G).
pose proof(f_equal (@memory 64 F) Entry:memory en=memory u)as A.
pose proof(f_equal (@memory 64 F) Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Row:reusable_instance_ready en hp r).
{ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(reusable_contents_frame s en hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) W eq_refl).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal (@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia. }
pose proof(f_equal snd Final:globals t=globals mid)as GT.
pose proof(f_equal (@globals 64 F) Exit:globals mid=globals fin)as GM.
pose proof(f_equal (@globals 64 F) Entry:globals en=globals u)as GE.
destruct(setter_keeps_frontier (w2n hp) en fin _ Me (ex_intro _ hp(conj P(conj(N.le_refl _)Hi))) Ev Logic.I)as(top & Pt & Span).
destruct(setter_keeps_heap_alignment en fin _ Me (ex_intro _ hp(conj P Al)) Ev Logic.I)as(h & Ph & Ah).
rewrite Pt in Ph;injection Ph as <-.
split;[exists top;split;[unfold heap_ptr_at;now rewrite GT,GM|auto]|split].
+ rewrite GT,GM;transitivity(FLOOKUP(globals en)(strlit "bal_accounts"));[exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,en)(proj1 Me) ltac:(vm_compute;reflexivity) _ _ Ev)|now rewrite GE,G].
+ intros b n a Low Width End Away Apart Cell;rewrite E,Z.
transitivity(memory en a);[|rewrite A;apply Write;unfold contained_word in Cell;unfold segment_apart in Away;lia].
apply(reusable_set_segment en fin hp r key (n2w 1) ret Row P Hi Me Tab Key Val Ev b n a Low Width End);[|exact Cell].
apply(proj1(apart_as_segments(fun c k=>c=b /\k=n)r));[intros c k x len [-> ->] In;exact(Apart x len In)|auto].
Qed.
End Qz17cc.

Module Qz17cd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11ab Qz11b3 Qz11b7 Qz11b8 Qz11ae Qz119d Qz11bd Qz11bf Qz159 Qz675 Qz672 Qz4f Qz670 Qz378 Qzc08 Qz1105 Qz17a4 Qz17b5 Qzd4 Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz17bb Qz11db Qz114a Qz114b Qz111f Qze97 Qz18 Qz17b8 Qz16af Qz1783.
Definition storage_index_private_reads {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=
index_owns rows R(fun _ _=>False)dir ks ns ord half b len \/directory_read_piece s hp dir parts records zones b len.
End Qz17cd.

Module Qz17ce.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11ab Qz11b3 Qz11b7 Qz11b8 Qz11ae Qz119d Qz11bd Qz11bf Qz159 Qz675 Qz672 Qz4f Qz670 Qz378 Qzc08 Qz1105 Qz17a4 Qz17b5 Qzd4 Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz17bb Qz11db Qz114a Qz114b Qz111f Qze97 Qz18 Qz17b8 Qz16af Qz1783.
Import Qz17cd Qz17a8 Qzebc.
Lemma storage_private_reads_bounds {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out:
xgroup_inv X origin s hp rows R out ->accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
catalog_directory s hp dir parts records zones ->
forall b len,storage_index_private_reads s hp dir rows R ks ns ord half parts records zones b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros Group AT Dir b len [[Region|Table]|Piece];[| |exact(directory_piece_bounds s hp dir parts records zones Dir b len Piece)].
- destruct Region as[L|[[]|(rec & r & Member & Seg)]];[exact(proj1(proj2 Group)b len L)|].
destruct(proj1(proj1(proj1 Group)) rec r Member)as(_ & _ & (_ & Ready & _) & _ & Low & End).
destruct Seg as[S|(-> & ->)];[exact(row_segment_bounds s hp r b len Ready S)|lia].
- destruct(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Table)as(ks' & ns' & ord' & pos & cap & Ly & End & Min & _ & _ & Seg).
pose proof(Qz1103.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
destruct Dir as(_ & _ & Floor & _);destruct Ly as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem register_storage_after_physical_frame {F} X(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=storage_index_private_reads s hp dir rows R ks ns ord half parts records zones in
xgroup_inv X origin s hp rows R out ->private_storage_apart rows R records zones ->
catalog_directory s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
(exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->owns_kept keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_with t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X t dir out).
Proof.
intros keep Inv Private Dir Base M AT (top & H & Al & Span) Keep Dom Byte Name Tables.
assert(Done:catalog_directory t top dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte H (proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(register_independent_storage_layout t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns X out top parts records zones Tables Done).
refine(storage_index_ownership_transfer X X origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private (proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(proj1(proj2(proj1 Inv))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz17ce.

Module Qz17cf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11ab Qz11b3 Qz11b7 Qz11b8 Qz11ae Qz119d Qz11bd Qz11bf Qz159 Qz675 Qz672 Qz4f Qz670 Qz378 Qzc08 Qz1105 Qz17a4 Qz17b5 Qzd4 Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz17bb Qz11db Qz114a Qz114b Qz111f Qze97 Qz18 Qz17b8 Qz16af Qz1783.
Import Qz17cd Qz17a8 Qzebc.
Import Qz116d Qz17a3.
Lemma storage_private_reads_apart {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out p size:
xgroup_inv X origin s hp rows R out ->accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
catalog_directory s hp dir parts records zones ->X p size ->catalog_protected_region parts records zones p size ->
forall b len,storage_index_private_reads s hp dir rows R ks ns ord half parts records zones b len ->segment_apart b len p size.
Proof.
intros Group AT Dir Xp (Cover & Rec & Zones) b len [[Region|Table]|Piece].
- destruct(proj1(proj2(proj1 Group))p size Xp)as(_ & _ & _ & Lists & Rows).
destruct Region as[L|[[]|(ad & r & Member & Seg)]].
+ destruct(Lists b len L);unfold segment_apart;auto.
+ destruct(Rows ad r Member)as(S & A);destruct Seg as[T|(-> & ->)];[specialize(S b len T)|];unfold segment_apart in *;tauto.
- exact(account_table_piece_apart s hp dir _ _ _ b len p size (accounts_at_elim _ _ _ _ _ ks ns ord half AT)
(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Xp))).
- exact(catalog_pieces_apart s hp dir parts records zones p size (proj2(proj2(proj2(proj2(proj2 Dir))))) Cover Rec Zones b len Piece).
Qed.
End Qz17cf.

Module Qz17d0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11ab Qz11b3 Qz11b7 Qz11b8 Qz11ae Qz119d Qz11bd Qz11bf Qz159 Qz675 Qz672 Qz4f Qz670 Qz378 Qzc08 Qz1105 Qz17a4 Qz17b5 Qzd4 Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz17bb Qz11db Qz114a Qz114b Qz111f Qze97 Qz18 Qz17b8 Qz16af Qz1783.
Import Qz17cd Qz17a8 Qzebc.
Import Qz17ce.
Definition storage_region_extension (hp top:word 64)(X Y:word 64->N->Prop):=
forall b len,Y b len ->X b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n top).
Theorem register_storage_after_physical_growth {F} X (Y:word 64->N->Prop)(origin s t:state 64 F)hp rows R out dir ks ns ord half parts records zones
bs pl rcount n bo arr tx log buf cell floor packet bytes msg fence first owns:
let keep:=storage_index_private_reads s hp dir rows R ks ns ord half parts records zones in
xgroup_inv X origin s hp rows R out ->private_storage_apart rows R records zones ->
catalog_directory s hp dir parts records zones ->sourceBase<=w2n dir ->mapped s ->
accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
(exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->owns_kept keep s t ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
registered_scan_tables t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall top,heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership Y t dir out).
Proof.
intros keep Inv Private Dir Base M AT (top & H & Al & Span) Keep Dom Byte Name Tables Ext.
assert(Growth:forall b len,Y b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n top /\(X b len \/w2n hp<=w2n b)).
{ intros b len S;destruct(Ext top H b len S)as[Old|(Fresh & L & W & E)];[|exact(conj L(conj W(conj E(or_intror Fresh))))].
destruct(proj1(proj2(proj1 Inv)) b len Old)as(L & W & E & _);split;[exact L|split;[exact W|split;[lia|now left]]]. }
assert(Done:catalog_directory t top dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte H (proj1 Span)(or_introl eq_refl)Name _).
intros b len D a C;exact(Keep b len a(or_intror D)C). }
apply(register_independent_storage_layout t bs pl rcount n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y out top parts records zones Tables Done).
refine(storage_index_ownership_transfer X Y origin s t hp top rows R out dir ks ns ord half parts records zones Inv Private (proj1(proj2 Dir))Base AT H Al Span Dom Byte Name _ _ _ _).
- intros b len a P C;exact(Keep b len a(or_introl(or_introl P))C).
- intros b len a P C;exact(Keep b len a(or_introl(or_intror P))C).
- intros b len P;destruct(Growth b len P)as(L & W & End & Case);split;[exact L|split;[exact W|split;[exact End|]]];destruct Case as[Old|Fresh];cycle 1.
+ split.
* intros c k Slice;pose proof(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k (or_introl(or_introl(or_introl Slice))));unfold segment_apart;lia.
* intros rec r Row;split.
-- intros c k Seg;assert(V:prot_regions rows R(fun _ _=>False)c k)by(right;right;exists rec,r;auto).
pose proof(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir c k (or_introl(or_introl V)));unfold segment_apart;lia.
-- assert(V:prot_regions rows R(fun _ _=>False)rec 24)by(right;right;exists rec,r;auto).
pose proof(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Inv AT Dir rec 24 (or_introl(or_introl V)));unfold segment_apart;lia.
+ exact(proj2(proj2(proj2(proj1(proj2(proj1 Inv))b len Old)))).
- apply separated_from_parts;intros b len [Slice|[Yb|Row]] c k Seg;pose proof(accounts_at_segments s hp dir _ _ ks ns ord half Base AT c k Seg)as(L & W & E & Sep).
+ exact(Sep b len(or_introl Slice)).
+ destruct(Growth b len Yb)as(_ & _ & _ & [Old|New]);[exact(Sep b len(or_intror(or_introl Old)))|unfold segment_apart;lia].
+ exact(Sep b len(or_intror(or_intror Row))).
Qed.
End Qz17d0.

Module Qz17d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz1740 Qzed2 Qz10e4 Qz10ed Qzc06.
Theorem code_lookup_row_array_origin {F}(s t:state 64 F)hp top tx key r q rv owns:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n tx ->w2n tx+72<=dimword 64 ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 40(table_address r) ->
instance_ready s hp r ->instance_ready t top q ->table_address q=table_address r ->
apart_from owns r ->(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall a,query_words key(table_bytes r)a ->exists b n,owns b n /\contained_word b n a) ->
w2n key+table_bytes r<=dimword 64 ->(forall b n,instance_segments r b n ->segment_apart key 52 b n) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros M H Al Hi Sk Gap Fit Ts (Domain & Slot) Ready FinalReady Same Away Bounds Query KeyFit Sep Run.
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- left;apply(reusable_address_unique s top hp q r);[|exact(fresh_instance_is_reusable _ _ _ Ready)|exact Same].
apply fresh_instance_is_reusable;exact(preserved_insert_row t s(eq_sym(f_equal fst Data))(eq_sym Dom)(eq_sym Byte) top q FinalReady).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(SlotU:leaf_table_slot u tx 40(table_address r)).
{ split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Slot|right;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(returning_mark_read u mid 40 "k" tx (table_address r) key (proj1 Mu) ltac:(now rewrite G) SlotU K Mark)
as(en & fin & ret & Tab & Key & Val & Entry & Ev & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(P:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G).
pose proof(f_equal (@memory 64 F) Entry:memory en=memory u)as A.
assert(R:instance_ready en hp r).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s en hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _)W eq_refl).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
- exact(eq_trans(f_equal (@be 64 F)Entry)B).
- intros b n a Seg Cell;rewrite A;apply Write;specialize(Sep b n Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia. }
assert(Q:instance_ready fin top q).
{ change(instance_ready(state_frame fin)top q);rewrite <-Exit;change(instance_ready mid top q).
exact(preserved_insert_row t mid(eq_sym(f_equal fst Final))(eq_sym Dom)(eq_sym Byte) top q FinalReady). }
exact(setter_array_origin en fin hp top r q owns key (n2w 1) ret R Q Same Away Bounds Query KeyFit P Al Hi Me Tab Key Val Ev).
Qed.
End Qz17d1.

Module Qz17d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cf Qz17cd Qz1783 Qz17b5 Qz11b8 Qz11b7 Qz11b3 Qz116d.
Import Qz17d0.
Theorem code_lookup_storage_extension {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X Y:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership Y t dir out).
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Ext.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Plain.
pose proof(code_lookup_registered_scan_tables s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Sk Order Early Plain Run)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qzdef.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key q rv M H A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Accounts as(_ & Base & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
refine(register_storage_after_physical_growth X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Base M AT Top _ Dom Byte KeptName Next (fun top T=>Ext hp top H T)).
intros p len a Phys Cell;destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir (Cover hp q H Row (proj2 Slot) c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qz17d2.

Module Qz17d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cf Qz17cd Qz1783 Qz17b5 Qz11b8 Qz11b7 Qz11b3 Qz116d.
Import Qz17d0.
Import Qz189 Qz17d1 Qzed2 Qz114f Qzc06 Qz10e4 Qz17d2.
Definition read_mark_regions {F}(s t:state 64 F)(X:word 64->N->Prop)b len:=
X b len \/(88<=w2n b /\24<=len /\(forall hp,heap_ptr_at s hp ->w2n hp<=w2n b) /\forall top,heap_ptr_at t top ->w2n b+len<=w2n top).
Lemma read_mark_regions_extend {F}(s t:state 64 F)hp top X:
heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X(read_mark_regions s t X).
Proof. intros H T b len [Old|(L & W & From & End)];[now left|right;exact(conj(From hp H)(conj L(conj W(End top T))))]. Qed.

Lemma read_mark_relocated_segments {F}(s t:state 64 F)hp top X r q:
heap_ptr_at s hp ->heap_ptr_at t top ->instance_ready t top q ->table_address q=table_address r ->
(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->(forall b len,instance_segments r b len ->X b len) ->
forall b len,instance_segments q b len ->read_mark_regions s t X b len.
Proof.
intros H T (Base & W & Wide & Live) Addr [->|Low] Cover b len Seg;[left;now apply Cover|].
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
destruct Live as(Min' & Ak & An & Ao & E & Shape).
assert(L:exists pos,insertion_table_layout t(table_address q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
assert(Header:b=table_address q /\len=88 \/w2n hp<=w2n b).
{ destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[left;apply Cover;left;auto|right].
split;[exact Lb|split;[exact Min|split]];intros p P;unfold heap_ptr_at in H,T,P;[rewrite H in P|rewrite T in P];injection P as <-;assumption.
Qed.

Theorem code_lookup_retains_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in let Y:=read_mark_regions s t X in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership X s dir out) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership Y t dir out) /\
forall top q,heap_ptr_at t top ->reusable_instance_ready t top q ->gas_cell t tx 40=Word(table_address q) ->forall b len,instance_segments q b len ->Y b len.
Proof.
intros owns key Y M Sk Order Early Xkey Cover Initial Run.
pose proof(code_lookup_storage_extension s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y out M Sk Order Early Xkey Cover Initial Run (fun hp top=>read_mark_regions_extend s t hp top X))as Next.
split;[exact Next|].
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Rest).
destruct Next as(RuntimeT & h & ps & rs & zs & os & fs & index & PH & Dt & Bt & Tt & Gt & StrongT & RestT).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & W & Str).
destruct(row_binding_member t tx _ _ spec Tt Member)as(xst & final & yst & Eqt & SlotT & Wt & Strt).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(InT:List.In final(os++fs))by(apply in_or_app;right;rewrite Eqt;apply in_elt).
assert(R:instance_ready s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(Rt:instance_ready t h final)by(apply StrongT;[exact InT|right;exists 40;split;[cbn;tauto|exact(proj2 SlotT)]]).
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Row:=fresh_instance_is_reusable s hp r R).
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,instance_segments r p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qzdef.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
destruct(code_lookup_physical_frame s t hp tx key r rv M H A Max Sk ltac:(lia) Fit Ts Slot Row Safe Run)as(_ & _ & Keep).
assert(WordFrame:gas_cell t tx 40=gas_cell s tx 40).
{ unfold gas_cell;apply(Keep tx 72).
- pose proof(Bounds tx 72 (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))));lia.
- lia.
- lia.
- unfold segment_apart;lia.
- intros p len Seg;exact(Apart tx 72 p len(or_intror(conj eq_refl eq_refl))Seg).
- unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Adr:table_address final=table_address r)by(pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(gas_cell s tx 40=Word(table_address r))in S0;change(gas_cell t tx 40=Word(table_address final))in S1;congruence).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Query:forall a,query_words key(table_bytes r)a ->exists b n,regular b n /\contained_word b n a).
{ intros a (j & J & ->);change(table_bytes r=52)in W;rewrite W in J;exists key,64;split;[apply Qzdef.active_key_region|].
unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(Al:aligned 3 key)by(apply aligned_align);apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
assert(KeyFit:w2n key+table_bytes r<=dimword 64)by(change(table_bytes r=52)in W;rewrite W;lia).
pose proof(code_lookup_row_array_origin s t hp h tx key r final rv regular M H A Max Sk ltac:(lia) Fit Ts Slot R Rt Adr Apart
(fun b len O=>Bounds b len(or_introl(or_introl O))) Query KeyFit Safe Run)as Origin.
intros top q Qt QR QS.
assert(Id:q=final)by(apply(reusable_address_unique t top h q final QR (fresh_instance_is_reusable t h final Rt));pose proof(proj2 SlotT)as Fd;change(gas_cell t tx 40=Word(table_address final))in Fd;congruence).
subst q;exact(read_mark_relocated_segments s t hp h X r final H PH Rt Adr Origin(Cover hp r H Row(proj2 Slot))).
Qed.
End Qz17d3.

Module Qz17d4.
Import Base Classical.
Import words.
Import panSem.
Import Qz11de Qz16af Qz1783 Qz17b5 Qz159 Qz378 Qz670 Qz170a Qze97 Qze99 Qze96 Qzc06 Qzc08 Qzed2.
Open Scope N_scope.

Definition first_beacon_storage_regions {F}(s:state 64 F)(dir buf packet b:word 64)(n:N):=
88<=w2n b /\24<=n /\(forall hp,heap_ptr_at s hp ->w2n b+n<=w2n hp) /\
segment_apart b n packet 96 /\(w2n b+n<=w2n dir \/w2n buf<=w2n b).




Lemma first_beacon_storage_row {F}(s:state 64 F)hp dir buf packet r b n:
heap_ptr_at s hp ->reusable_instance_ready s hp r ->w2n buf<=w2n(table_address r) ->
instance_segments r b n ->segment_apart b n packet 96 ->first_beacon_storage_regions s dir buf packet b n.
Proof.
intros H Ready Low Piece Away;pose proof(reusable_table_start s hp r b n Ready Piece)as Floor.
destruct Ready as(Base & Width & Wide & Live);pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Piece)as(L & Size & End).
assert(High:w2n buf<=w2n b)by lia;unfold first_beacon_storage_regions;refine(conj L(conj Size(conj _(conj Away(or_intror High))))).
intros top P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact End.
Qed.







Lemma first_beacon_regions_before_packet {F}(s:state 64 F)dir buf packet floor scratch:
112<=floor ->floor<=w2n dir ->floor<=w2n packet ->
88<=w2n scratch ->w2n scratch+52<=floor ->
88<=w2n buf ->w2n buf+64<=w2n packet ->
(forall hp,heap_ptr_at s hp ->w2n packet<=w2n hp) ->
let X:=first_beacon_storage_regions s dir buf packet in
X(n2w 88)(floor-88) /\X scratch 52 /\X buf 64.
Proof.
intros Low Dir End Slo Shi Blo Bhi Fits X.
assert(Before:forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
(w2n b+n<=w2n dir \/w2n buf<=w2n b) ->X b n).
{ intros b n L Size Bound Side;refine(conj L(conj Size(conj _(conj(or_introl Bound)Side)))).
intros hp H;specialize(Fits hp H);lia. }
split;[|split];apply Before;change(w2n(n2w 88:word 64))with 88;try lia;try(left;lia);right;lia.
Qed.
End Qz17d4.

Module Qz17d5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import Qz11de Qz11dc Qz11dd Qz17d4 Qz17b5 Qz1783 Qz16af Qz111f Qz116d Qz17a4 Qz378 Qz670 Qz11b4 Qz17a8 Qz17a3 Qz11b8 Qz11ab Qz1102 Qz159 Qz11ae Qzc08 Qz6a4 Qz1104 Qz4f Qz11b3 Qz11bb.
Open Scope N_scope.

Definition protected_directory_region {F}(s:state 64 F)hp dir b n:=
exists P vals,accounts_state s hp dir P vals /\covers_list_region P b n.

Theorem physical_registered_storage_seed {F}(s:state 64 F) prior (X:word 64->N->Prop) buf lo slabfloor packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes:
96<=bytes ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
slab_joint prior buf lo slabfloor s ->88<=w2n packet ->w2n slabfloor<=w2n packet ->
(forall hp,heap_ptr_at s hp ->w2n packet+96<=w2n hp) ->
(forall hp,heap_ptr_at s hp ->forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\segment_apart b n packet 96 /\
((w2n b+n<=w2n lo \/w2n slabfloor<=w2n b) \/protected_directory_region s hp dir b n)) ->
registered_scan_with s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet).
Proof.
intros Width (Runtime & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H1 & I & J & K & L & M & N1 & O & P & Q & Heat & IX).
intros(heap & acc & ks & ns & ord & half & ix & H & Al & FH & Lim & XB & GA & Base & AT & ASpan & GI & W & Ready & ISpan & Sep) Low Next Room Cover.
assert(Inv:xgroup_inv X s s heap empty_rows(out_region packet)packet).
{ apply(empty_xgroup_inv X s heap packet H Al Lim Low (Room heap H)).
intros b n Xb;destruct(Cover heap H b n Xb)as(LowB & Wide & EndB & Disj & _);auto. }
assert(Same:hp=heap) by (unfold heap_ptr_at in A,H;rewrite H in A;now injection A). subst hp.
pose proof (proj1(proj2 B)) as Dir.
assert(DA:dir=acc) by (rewrite GA in Dir;now injection Dir). subst dir.
split;[exact Runtime|exists heap,parts,records,zones,old,fresh,index].
do 17 (split;[assumption|]). split;[split;[exact Heat|]|exact IX].
exists s,empty_rows,(out_region packet);split;[exact Inv|split].
- split;[exact GA|split;[exact Base|]].
apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
apply(accounts_at_frame s s heap heap acc _ _ _ _ ks ns ord half AT(N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |intros v V;exact V].
apply separated_from_parts;intros b n Owned c k Seg;destruct(ASpan c k Seg)as(LeftBound & U).
destruct Owned as[(-> & ->)|[Xb|(rec & r & [] & _)]].
+ unfold segment_apart;lia.
+ destruct(Cover heap H b n Xb)as(_ & _ & _ & _ & [[Old|New]|Physical]);try(unfold segment_apart;lia).
destruct Physical as(P0 & vals & Account & base & size & Part & LB & UB).
pose proof(account_table_piece_apart s heap acc P0 vals _ c k base size Account (accounts_at_table_piece s heap acc _ _ ks ns ord half c k AT Seg)Part)as Away;unfold segment_apart in *;lia.
- intros c k [(-> & ->)|(p & r & [] & _)].
destruct Heat as ((_ & RA & ZA) & Warm).
split.
+ intros ad R. specialize(RA ad R). unfold segment_apart in *;lia.
+ intros b len(ad & j & R & Z). specialize(ZA ad j b len R Z). unfold segment_apart in *;lia.
Qed.
End Qz17d5.

Module Qz17d6.
Import Base Classical.
Import words.
Import panSem.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz1783 Qz17b5 Qz111f Qze97 Qze99 Qz6a5 Qzf0d Qz6a4 Qz8c5 Qzc0c Qzd60 Qzed2 Qz159 Qz378 Qz670 Qze96 Qzc06 Qzc08 Qz184 Qz153 Qzd4 Qz1 Qz4f Qz1102 Qz1104 Qz17a3.
Open Scope N_scope.

Definition first_beacon_physical_regions {F}(s:state 64 F)dir buf packet b len:=
first_beacon_storage_regions s dir buf packet b len \/
(88<=w2n b /\24<=len /\segment_apart b len packet 96 /\
forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp /\protected_directory_region s hp dir b len).

Lemma seed_first_beacon_physical_regions {F}(s:state 64 F) prior buf dir packet bs pl rows count bo arr tx log cell floor msg fence first owns bytes:
96<=bytes ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
slab_joint prior buf dir buf s ->88<=w2n packet ->w2n buf<=w2n packet ->(forall hp,heap_ptr_at s hp ->w2n packet+96<=w2n hp) ->
registered_scan_with s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns
(storage_scan_ownership (first_beacon_physical_regions s dir buf packet) s dir packet).
Proof.
intros W T S L G Fit;apply(physical_registered_storage_seed s prior _ buf dir buf packet bs pl rows count bo arr tx log cell dir floor msg fence first owns bytes W T S L G Fit).
intros hp H b n [(Base & Size & End & Apart & Slab)|(Base & Size & Apart & Ready)].
- exact(conj Base(conj Size(conj(End hp H)(conj Apart(or_introl Slab))))).
- destruct(Ready hp H)as(End & P);exact(conj Base(conj Size(conj End(conj Apart(or_intror P))))).
Qed.

Import finite_map.
Import Qz6aa Qzd5d Qz107e Qz10e4.
Theorem first_beacon_record_row {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec (block:bool):
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->List.In spec(if block then block_rows++[account_index_table] else tx_rows) ->
heap_ptr_at s hp ->reusable_instance_ready s hp row ->gas_cell s (if block then bs else tx)(record_offset spec)=Word(table_address row) ->
forall b len,instance_segments row b len ->first_beacon_physical_regions s dir buf packet b len.
Proof.
intros (Runtime & h & parts & records & zones & old & fresh & ix & H & Directory & B & T & Group & Strong & Sep & Rest) P Width Member Hp Ready Field b len Piece.
assert(Find:exists q,List.In q(old++fresh) /\gas_cell s (if block then bs else tx)(record_offset spec)=Word(table_address q)).
{ destruct block;cbn in Member |- *;[destruct(row_binding_member s bs _ _ spec B Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q & InQ & Fd).
assert(Q:row=q)by(apply(reusable_address_unique s hp h row q Ready(proj1(proj1 Group q InQ)));congruence).
subst q;destruct(Sep row InQ b len Piece)as(Cover & _).
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
assert(Find:exists q,List.In q(old0++fresh0) /\gas_cell s (if block then bs else tx)(record_offset spec)=Word(table_address q)).
{ destruct block;cbn in Member |- *;[destruct(row_binding_member s bs _ _ spec Bl Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact(proj2 Slot)]|destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & Eq & Slot & W & Str);exists q;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact(proj2 Slot)]]. }
destruct Find as(q & I0 & Field0);assert(I:List.In q((old0++fresh0)++warm))by(apply in_or_app;now left).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(Q:row=q)by(apply(reusable_address_unique s hp heap row q Ready Rq);congruence).
subst q;specialize(Aq packet bytes b len P Piece).
destruct Ready as(Base & Width0 & Wide & Live);destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Piece)as(L & Size & End).
right;refine(conj L(conj Size(conj _ _)));[unfold segment_apart in *;lia|].
intros top At;unfold heap_ptr_at in At,H,Hp;rewrite Hp in At,H;injection At as <-;injection H as <-.
split;[exact End|]. destruct Directory as(_ & _ & _ & _ & Index & _).
exists parts,(framed_builder_value s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.

Theorem first_beacon_transaction_row {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->List.In spec tx_rows ->
heap_ptr_at s hp ->reusable_instance_ready s hp row ->gas_cell s tx(record_offset spec)=Word(table_address row) ->
forall b len,instance_segments row b len ->first_beacon_physical_regions s dir buf packet b len.
Proof. exact(first_beacon_record_row s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row spec false). Qed.

Theorem first_beacon_builder_index_row {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns hp row:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
96<=bytes ->heap_ptr_at s hp ->reusable_instance_ready s hp row ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address row)) ->
forall b len,instance_segments row b len ->first_beacon_physical_regions s dir buf packet b len.
Proof.
intros(_ & h & parts & records & zones & old & fresh & ix & H & Directory & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX) Wide Hp R Field b len Piece.
pose proof(fresh_instance_is_reusable s h ix Ready)as Ri.
assert(E:row=ix)by(apply(reusable_address_unique s hp h row ix R Ri);rewrite Field in Name;now injection Name).
subst ix;destruct(SI b len Piece)as(Cover & _);pose proof(IX b len Piece)as Away.
destruct R as(Base & W & Stride & Live);destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride b len Piece)as(L & Size & End).
right;refine(conj L(conj Size(conj _ _)));[unfold segment_apart in *;lia|].
intros top At;unfold heap_ptr_at in At,H,Hp;rewrite Hp in At,H;injection At as <-;injection H as <-.
split;[exact End|]. destruct Directory as(_ & _ & _ & _ & Index & _).
exists parts,(framed_builder_value s parts(fun _ ad=>records ad));exact(conj Index Cover).
Qed.
End Qz17d6.

Module Qz17d7.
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
Import Qz15b1 Qz1396 Qz8c5 Qzc0c Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz1783 Qz17b5 Qz17b8 Qz17c6.
Import Qz6a5 Qzd60 Qze99 Qzf0d Qz15ba.
Import Qze98 Qze96 Qzefe Qz17c7 Qz8f2.
Definition protected_account_read_mark {F}(s:state 64 F)bs tx (X:word 64->N->Prop):=
X(block_key_address bs)52 /\forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->
gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len.

Lemma protected_account_read_mark_frame {F}(s t:state 64 F)bs tx X:
state_frame t=state_frame s ->protected_account_read_mark s bs tx X ->protected_account_read_mark t bs tx X.
Proof.
intros Frame [K Old];split;[exact K|];intros hp r H R S.
apply(Old hp r);[change(heap_ptr_at(state_frame t)hp)in H;rewrite Frame in H;exact H|
destruct R as(B & W & Wide & Content);refine(conj B(conj W(conj Wide _)));apply(reusable_contents_frame t s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl (f_equal (@memaddrs 64 F)(eq_sym Frame)) (f_equal (@be 64 F)(eq_sym Frame)));intros;exact(f_equal(fun z=>memory z _)(eq_sym Frame))|
change(gas_cell(state_frame t)tx 40=Word(table_address r))in S;rewrite Frame in S;exact S].
Qed.
Theorem account_vector_retains_read_mark {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
protected_account_read_mark u bs tx X ->protected_account_read_mark z bs tx X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained (K & Cover).
split;[exact K|]. intros top q Pt Q SlotT b0 len Piece.
pose proof Tables as(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec T Member)as(xs & row & ys & Eq & Bind & W & Str).
assert(InR:List.In row(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G row InR))as R.
pose proof(proj2 Bind)as Slot;change(gas_cell u tx 40=Word(table_address row))in Slot.
pose proof(account_vector_retains_transaction_row start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained spec Member hp row H R Slot top q Pt Q SlotT)as E.
subst q;exact(Cover hp row H R Slot b0 len Piece).
Qed.
Import Qz17d3 Qz17d2 Qz17d6 Qzdef Qzd62 Qzdf7.



Lemma get_code_preserves_protected_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->protected_account_read_mark s bs tx X ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership X s dir out) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
let Y:=read_mark_regions s t X in registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (storage_scan_ownership Y t dir out) /\protected_account_read_mark t bs tx Y.
Proof.
intros owns M Sk Order Early [K Old] Init Run Y.
destruct(code_lookup_retains_read_mark s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X out M Sk Order Early K Old Init Run)as(Final & Covers).
exact(conj Final(conj(or_introl K)Covers)).
Qed.
End Qz17d7.

Module Qz17d8.
Import Base Classical.
Import words.
Import panSem.
Import Qzd65 Qz6aa Qzd5d Qz8c5 Qzc0c Qze97 Qz1395.
Lemma bound_runtime_lists_agree {F}(s:state 64 F)h hp bs tx msg old fresh warm os fs ws owns:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s h owns((os++fs)++ws) ->
old=os /\fresh=fs /\warm=ws.
Proof.
intros B T W Final B1 T1 W1 G;split;[|split].
- apply(reusable_bound_rows_agree s hp h bs _ _ _ B B1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(reusable_bound_rows_agree s hp h tx _ _ _ T T1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto.
- apply(reusable_bound_rows_agree s hp h msg _ _ _ W W1);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto.
Qed.
End Qz17d8.

Module Qz17d9.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz17c.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz17c.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz17d8.
Theorem registered_allocation_runtime_with_words {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp old fresh warm,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) /\
runtime_tables_owning t bs tx msg fence first owns /\(forall a,contained_word msg 176 a ->memory t a=memory s a) /\
forall hp warm,heap_ptr_at s hp ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->forall r b k a,List.In r warm ->instance_segments r b k ->contained_word b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Disjoint Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold heap_ptr_at in Ph;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ph;injection Ph as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Rt H)as(os0 & fs0 & ws0 & Block & TxRows & Warm & Gr & Recover).
assert(O:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Bl Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(T:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tr TxRows);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
set(rows0:=(old++fresh)++ws0).
set(pinned:=fun (b:word 64)(k:N)=>(b=bs /\k=80)\/(b=tx /\k=72)\/(b=msg /\k=176)\/exists r,List.In r rows0 /\instance_segments r b k).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]|(-> & ->)];try(unfold sourceBase in Low;lia).
destruct(proj1(proj1 Gr r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S). }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]|Buf] Seg.
- pose proof(Apart (n2w 88)(w2n bs+80-88)q m (or_introl(conj eq_refl eq_refl)) Seg)as A.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in A;unfold sourceBase in Low;lia.
- apply(Apart _ _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) Seg).
- destruct(proj1(Disjoint hp index H Name Ready q m Seg));[right|left];assumption.
- apply in_app_or in I as[I|I].
+ apply(Apart _ _ _ _ (or_intror(or_intror(ex_intro _ r(conj I S)))) Seg).
+ destruct(proj2(Disjoint hp index H Name Ready q m Seg)ws0 r b k Warm I (proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) S);[right|left];assumption.
- exact(Scratch b k q m Buf Seg). }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
destruct allocation_record_names as[(G1 & B1)(G2 & B2)].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg rows0 a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(r & b & k & I & S & Cell)]]].
- apply(Words bs 80 a (or_introl(conj eq_refl eq_refl)) B);unfold contained_word in B;left;lia.
- apply(Words tx 72 a (or_intror(or_introl(conj eq_refl eq_refl))) T);unfold contained_word in T;right;lia.
- apply(Words msg 176 a (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))) Msg);unfold contained_word in Msg;right;lia.
- apply(Words b k a (or_intror(or_intror(or_intror(ex_intro _ r(conj I S))))) Cell).
destruct(proj2(proj1 Gr r I)buf 64 b k Buf S);unfold contained_word in Cell;[right|left];lia. }
split.
{ intros h xs ys zs H0 BX TY WZ G0.
destruct(bound_runtime_lists_agree s h hp bs tx msg old fresh ws0 xs ys zs owns Bl Tr Warm Gr BX TY WZ G0)as(<- & <- & <-);exact Keep. }
split;[exact(Recover t top Ptr A Span (run_keeps_key _ _ G1 (allocation,s) C B1 _ _ Run) (run_keeps_key _ _ G2 (allocation,s) C B2 _ _ Run) Dom Byte Keep)|].
split;[intros a W;apply Keep;right;right;left;exact W|].
intros h rs _ Rw Rready r b k a Member Seg Cell.
assert(E:rs=ws0)by(apply(reusable_bound_rows_agree s h hp msg _ _ _ Rw Warm Rready);intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
subst rs;apply Keep;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact Member|auto].
Qed.
End Qz17d9.

Module Qz17da.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz17c.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz17c.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz17d9.
Theorem registered_allocation_runtime {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\(forall a,contained_word msg 176 a ->memory t a=memory s a) /\
forall hp warm,heap_ptr_at s hp ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->forall r b k a,List.In r warm ->instance_segments r b k ->contained_word b k a ->memory t a=memory s a.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run.
exact(proj2(registered_allocation_runtime_with_words initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)).
Qed.
End Qz17da.

Module Qz17db.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz10e8 Qz111f Qz114b Qz16ac Qz1157 Qz1155 Qz17da Qz114f Qz114d Qz114a Qz15bb Qze98 Qz1103 Qz1136 Qze96 Qz116d Qz15bc Qz10eb.
Theorem registered_account_index_allocation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
Tables s ->index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final & MsgWords & WarmWords).
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=directory_read_piece s hp dir parts records zones).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/pieces b k \/(b=packet /\k=bytes)).
assert(PacketRange:88<=w2n packet /\24<=bytes /\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(r & I & S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S).
- exact(directory_piece_bounds s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [[A|[P|(-> & ->)]]|S] Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov & Rows & Lists).
exact(catalog_pieces_apart s hp dir parts records zones q m (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(more:=external_regions parts hp top).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> & _)];[exact P|left;exact P]).
assert(Ret:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more records zones b k).
{ intros b k ((p & n0 & P & L & U) & Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Dt:catalog_directory t top dir more records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts more records zones Dir (path_mapped _ _ _ _ M Root) Dom Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(allocation,s) C (proj2 fill_preserves_account_directory) _ _ Run) _).
intros b k P a Cell;apply(Words b k a (or_intror(or_introl P)) Cell).
destruct Regions as(_ & _ & _ & (Cov & Rows & Lists) & _).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(OwnBuf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a (or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg))))) Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold contained_word in Cell;[right|left];lia. }
assert(Fb:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a (or_introl(or_introl(conj eq_refl eq_refl))));unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Cell);unfold contained_word in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->reusable_instance_ready s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
assert(HeatT:catalog_warm_rows t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+ destruct(WarmReady r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+ intros b k Seg;apply Ret;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
split;[exact Final|exists top,more,records,zones,old,fresh,(replace_arrays index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- exact(runtime_group_data_frame s t hp top _ _ G (proj1 Span) Dom Byte (fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:instance_ready s hp r).
{ apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Ft;unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte (RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m (or_introl(or_introl O)) Seg).
- intros b k q m O Seg;exact(Kept b k q m (or_intror O) Seg).
- exact(catalog_relocated_table s t hp top dir parts records zones index (replace_arrays index arrays) Dir Safe New eq_refl Origin).
- destruct Regions as(B & T & X & S & K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qz17db.

Module Qz17dc.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Theorem registered_index_allocation_fields {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial(index_record_alloc false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(index_record_alloc false,s)=(Some(panSem.Return rv),t) ->
scan_table_descriptor_words s t tx /\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128 /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros M Base Root Low Before Hi Align KB (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(table_address index)+88<=w2n hp)by(exact(proj2(instance_span s hp index _ _ Ready (or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index)by(intros b k q m [[A|(-> & ->)]|A] Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(instance_span s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
split.
- split.
+ unfold gas_cell;apply(Words tx 72);[left;right;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
+ intros aw Slot off In;set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member s tx _ _ spec Tr ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & W & Str).
change(gas_cell s tx 16=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
assert(Pin:pinned(table_address q)88)by(left;right;right;exists q;auto).
destruct(Range _ _ (or_introl Pin))as(_ & _ & End).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
unfold gas_cell;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q) _ _ _ _ Own Seg);[right|left];lia.
- intros a Lo [End|(End & Outside)].
+ apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+ apply(Words(n2w 88)prefix);[right;auto|unfold contained_word,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qz17dc.

Module Qz17dd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11ab Qz11b3 Qz11b7 Qz11b8 Qz11ae Qz119d Qz11bd Qz11bf Qz159 Qz675 Qz672 Qz4f Qz670 Qz378 Qzc08 Qz1105 Qz17a4 Qz17b5 Qzd4 Qz1.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz17bb Qz11db Qz114a Qz114b Qz111f Qze97 Qz18 Qz17b8 Qz16af Qz1783.
Import Qz17cd Qz17a8 Qzebc.
Import Qz116d Qz17a3.
Import Qz17ce Qz1180.
Lemma storage_private_reads_floor {F} X(origin s:state 64 F)hp dir rows R ks ns ord half parts records zones out low length:
xgroup_inv X origin s hp rows R out ->accounts_at s hp dir(prot_regions rows R X)(acc_vals rows)ks ns ord half ->
catalog_directory s hp dir parts records zones ->catalog_address_floor dir records zones low ->
X(n2w 88)length ->low<=88+length ->
forall b len,storage_index_private_reads s hp dir rows R ks ns ord half parts records zones b len ->low<=w2n b.
Proof.
intros Group AT Dir Floor Old End b len Phys.
destruct(storage_private_reads_bounds X origin s hp dir rows R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L & Size & _).
assert(Use:segment_apart(n2w 88)length b len ->low<=w2n b)by(change(88+length<=w2n b \/ w2n b+len<=88 ->low<=w2n b);lia).
destruct Phys as[[Reg|Table]|Piece].
- apply Use;destruct(proj1(proj2(proj1 Group)) _ _ Old)as(_ & _ & _ & Lists & Rows).
destruct Reg as[V|[[]|(ad & r & Member & [T|(-> & ->)])]];[exact(Lists b len V)|exact(proj1(Rows ad r Member)b len T)|exact(proj2(Rows ad r Member))].
- pose proof(account_table_piece_apart s hp dir _ _ _ b len _ _ (accounts_at_elim _ _ _ _ _ ks ns ord half AT)
(accounts_at_table_piece s hp dir _ _ ks ns ord half b len AT Table)(or_intror(or_introl Old)))as Disj.
apply Use;unfold segment_apart in *;tauto.
- exact(catalog_read_piece_floor s hp dir parts records zones low (proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece).
Qed.
End Qz17dd.

Module Qz17de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qz8c3 Qzaa7 Qz16b0 Qz1151 Qzdef Qz1030.
Import Qz1049 Qzd5d Qzd5e ProtectedGlobal Qz74.
Theorem index_key_registered_scan_tables {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
scan_table_descriptor_words s t tx /\forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Proof.
intros base owns Piece M K Low Hi Inv Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
split;[exact(registered_scan_scratch_frame s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv (or_introl(conj eq_refl eq_refl)) Low Hi Own G D Byte Words)|].
exact(conj(scan_descriptor_scratch_frame s t bs tx msg fence first owns buf 64 (proj1 Inv) Own ltac:(lia) Hi Words)Words).
Qed.
End Qz17de.

Module Qz17df.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Import Qz1780.
Theorem registered_index_separation_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp (top:word 64) lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->heap_ptr_at s hp ->w2n hp<=w2n top ->lo<=w2n bs ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory t a=memory s a) ->
index_message_separation t msg.
Proof.
intros owns (Rt & h & parts & records & zones & old & fresh & index & Ph & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) S H Grow Low IxLo Before Hi Nt Dom Byte Keep.
destruct Rt as(h0 & os & fs & ws & P0 & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & More).
unfold heap_ptr_at in H,Ph,P0;rewrite H in Ph,P0;injection Ph as <-;injection P0 as <-.
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(index_separation_memory_frame s t msg hp top index ws S H ltac:(lia) Grow Name Nt Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a [L U];apply Keep;try lia;right;lia.
- intros b k a Seg [L U];pose proof(instance_span s hp index b k Ready Seg).
apply Keep;try lia;destruct(Scratch buf 64 b k(conj eq_refl eq_refl)Seg);[right|left];lia.
- intros r I b k a Seg [L U];destruct(proj1 Gr r(in_or_app _ _ _ (or_intror I)))as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Lb & Min & End).
pose proof(Avoid _ _ _ _ Prefix Seg)as Pos;unfold segment_apart in Pos;change(w2n(n2w 88:word 64))with 88 in Pos.
apply Keep;try lia;destruct(Avoid _ _ _ _ Buf Seg);[right|left];lia.
Qed.
End Qz17df.

Module Qz17e0.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Import Qz17de Qz1049 ProtectedGlobal Qz17df.
Theorem index_piece_separation {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(p,s)=(None,t) ->index_message_separation t msg.
Proof.
intros owns Piece M K Low Hi Inv Stable Run.
destruct(proj1 Inv)as(hp & os & fs & ws & H & _).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(registered_index_separation_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp 0 Inv Stable H (N.le_refl _) ltac:(lia) ltac:(lia) Low Hi _ D Byte _).
- refine(ProtectedGlobal.globals_check_sound (builder_index_name false) _ (routine_keeps_global_sound _ 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity.
- intros a _ _;exact(Words a).
Qed.
End Qz17e0.

Module Qz17e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17de Qz1049 Qz17e0 Qz16b0 ProtectedGlobal Qzd65 Qze99 Qzed2 Qz6aa Qzd5d Qzd60 Qz6a5.
Definition account_index_tables_covered {F}(s:state 64 F)bs (X:word 64->N->Prop):=
forall hp r,heap_ptr_at s hp ->instance_ready s hp r ->
(gas_cell s bs 72=Word(table_address r) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r))) ->
forall b len,instance_segments r b len ->X b len.
Lemma account_index_covered_frame {F}(s t:state 64 F)bs X:
state_frame t=state_frame s ->account_index_tables_covered s bs X ->account_index_tables_covered t bs X.
Proof.
intros E Old hp r H R S;apply(Old hp r);[change(heap_ptr_at(state_frame t)hp)in H;now rewrite E in H|change(instance_ready(state_frame t)hp r)in R;now rewrite E in R|].
destruct S as[B|I];[left;change(gas_cell(state_frame t)bs 72=Word(table_address r))in B;now rewrite E in B|right;change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address r)))in I;now rewrite E in I].
Qed.
Theorem account_index_key_storage {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->account_index_tables_covered s bs X ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X s dir out) ->
evaluate(p,s)=(None,t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X t dir out) /\account_index_tables_covered t bs X.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Run.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
split.
- refine(register_storage_after_physical_frame X origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT (ex_intro _ hp(conj Stop(conj Al(conj(N.le_refl _)Max)))) _ Dom Byte (f_equal(fun g=>FLOOKUP g (strlit "bal_accounts"))Gl) Final).
intros b len a Phys Cell0;apply Words;pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb (proj1(proj2(proj2(proj2 Regions)))) b len Phys)as Away;unfold contained_word,segment_apart in *;lia.
- assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,instance_ready s hp r ->(forall b len,instance_segments r b len ->segment_apart buf 64 b len) ->read_table_instance t(table_address r)=read_table_instance s(table_address r)).
{ intros r Rdy A;assert(S:instance_segments r(table_address r)88)by(left;auto).
pose proof(instance_span s hp r _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address r)off=gas_cell s(table_address r)off).
{ intros off O;unfold gas_cell;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold segment_apart in A;lia. }
unfold read_table_instance,read_table_word;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,instance_ready s hp q /\table_address q=table_address r /\(gas_cell s bs 72=Word(table_address q) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q))) /\(forall b len,instance_segments q b len ->segment_apart buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Kept:gas_cell t bs 72=gas_cell s bs 72)by(unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ (or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ) buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q & Q & Id & Old & Away).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r(fresh_instance_is_reusable t h r Rt)),<-Id,(Same q Q Away);exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End Qz17e1.

Module Qz17e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17de Qz1049 Qz17e0 Qz16b0 ProtectedGlobal Qzd65 Qze99 Qz6aa Qzd5d Qzd60 Qz6a5.
Import Qz17e1 Qzed2 Qz10e4.
Definition unchanged_index_header {F}(s t:state 64 F) (p:word 64):=
forall a,contained_word p 88 a ->memory t a=memory s a.
Theorem account_index_covered_words {F}(s t:state 64 F)hp bs block ix (X:word 64->N->Prop):
heap_ptr_at s hp ->instance_ready s hp block ->instance_ready s hp ix ->
gas_cell s bs 72=Word(table_address block) ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
gas_cell t bs 72=gas_cell s bs 72 ->FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
unchanged_index_header s t(table_address block) ->unchanged_index_header s t(table_address ix) ->
account_index_tables_covered s bs X ->account_index_tables_covered t bs X.
Proof.
intros Hp B I Field Name Cell NameEq HB HI Cover.
assert(Same:forall h r q,instance_ready t h r ->instance_ready s hp q ->table_address r=table_address q ->unchanged_index_header s t(table_address q) ->r=q).
{ intros h r q R Q Eq Keep;assert(End:w2n(table_address q)+88<=w2n hp)by(exact(proj2(instance_span s hp q _ _ Q(or_introl(conj eq_refl eq_refl))))).
assert(Kp:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address q)off=gas_cell s(table_address q)off).
{ intros off O;unfold gas_cell;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(D:read_table_instance t(table_address q)=read_table_instance s(table_address q))by(unfold read_table_instance,read_table_word;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite <-(read_reusable_instance t h r(fresh_instance_is_reusable t h r R)),Eq,D;exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Q)). }
intros h r P R [FieldT|NameT].
- assert(E:r=block)by(apply(Same h r block R B);[congruence|exact HB]).
subst r;exact(Cover hp block Hp B(or_introl Field)).
- assert(E:r=ix)by(apply(Same h r ix R I);[rewrite NameEq,Name in NameT;now injection NameT|exact HI]).
subst r;exact(Cover hp ix Hp I(or_intror Name)).
Qed.
End Qz17e2.

Module Qz17e3.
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
Import Qz15b1 Qz1396 Qz8c5 Qzc0c Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz1783 Qz17b5 Qz17b8 Qz17c6.
Import Qz6a5 Qzd60 Qze99 Qzf0d Qz15ba.
Import Qz17e2 Qz17e1 Qzd5a.
Import ListNotations.
Theorem account_vector_retains_index_coverage {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
forall X,account_index_tables_covered u bs X ->account_index_tables_covered z bs X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build (reached_trans _ _ _ _ _ _ Scan At) Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
intros X Cover.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member u bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & W & Str).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])).
{ change(List.In f(map fst account_vector_targets));apply in_map_iff;exists(f,cmd);auto. }
assert(Closed:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build (reached_trans _ _ _ _ _ _ Scan At))))as Code.
eapply(account_index_covered_words u z hp bs q ix X);[exact H|exact(Strong q InQ(or_introl Old))|exact Ready|exact(proj2 Bind)|exact Name| |exact(run_keeps_key _ _ vector_index_closed (cmd,u) Code Closed _ _ Run)| | |exact Cover].
- unfold gas_cell;apply(Keep bs 80);[exact(proj1 Regions)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
- intros a InA;apply(Keep _ 88 a (Sep q InQ _ _ (or_introl(conj eq_refl eq_refl))) InA).
- intros a InA;apply(Keep _ 88 a (SI _ _ (or_introl(conj eq_refl eq_refl))) InA).
Qed.
End Qz17e3.

Module Qz17e4.
Import Qzd65.
Import Qz1395.
Import Base Classical.
Import words.
Import panSem.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz1783 Qz17b5 Qz111f Qze97 Qze99 Qz6a5 Qzf0d Qz6a4 Qz8c5 Qzc0c Qzd60 Qzed2 Qz159 Qz378 Qz670 Qze96 Qzc06 Qzc08 Qz184 Qz153 Qzd4 Qz1 Qz4f Qz1102 Qz1104 Qz17a3.
Open Scope N_scope.

Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qz10e4 Qzd5d Qz171c Qz1321.
Import Qz15c5 Qzd5b Qz6a8 Qz6aa Qz6a6.
Import Qz8c Qz17e2 Qz4a Qzc09.
Lemma bound_row_address_origin {F}(s t:state 64 F)base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row t base)specs ys ->
(forall spec,List.In spec specs ->gas_cell t base(record_offset spec)=gas_cell s base(record_offset spec)) ->
forall q,List.In q ys ->exists r,List.In r xs /\table_address q=table_address r.
Proof.
intros B;revert ys;induction B as[|spec r rest rs Bound Tail IH];intros ys T Words q J;inversion T;subst;[contradiction|].
lazymatch goal with Other:represents_block_row t base spec ?peer|-_=>destruct J as[<-|J];[exists r;split;[now left|pose proof(proj2(proj1 Bound))as E;pose proof(proj2(proj1 Other))as E2;change(gas_cell t base(record_offset spec)=Word(table_address peer))in E2;rewrite Words in E2 by(now left);congruence]|]end.
destruct(IH _ ltac:(eassumption) (fun sp InS=>Words sp(or_intror InS))q J)as(item & I & E);exists item;auto using in_cons.
Qed.
Lemma unchanged_row_header_identity {F}(s t:state 64 F)hp top r q:
reusable_instance_ready s hp r ->reusable_instance_ready t top q ->table_address q=table_address r ->
unchanged_index_header s t(table_address r) ->q=r.
Proof.
intros R Q Eq Keep;pose proof R as(Base & Width & Stride & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride _ _ (or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Kp:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address r)off=gas_cell s(table_address r)off).
{ intros off O;unfold gas_cell;apply Keep;assert(off+8<=88)by(cbn in O;lia);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(D:read_table_instance t(table_address r)=read_table_instance s(table_address r))by(unfold read_table_instance,read_table_word;repeat rewrite Kp by(cbn;tauto);reflexivity).
rewrite <-(read_reusable_instance t top q Q),Eq,D;exact(read_reusable_instance s hp r R).
Qed.
Theorem lookup_coverage_row_changes {F}(s t:state 64 F)bs tx msg owns hp old fresh warm (X Y:word 64->N->Prop):
heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->covers_runtime_lookup s bs tx msg owns X ->
(forall b len,X b len ->Y b len) ->
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
(forall r q top,List.In r((old++fresh)++warm) ->heap_ptr_at t top ->reusable_instance_ready t top q ->table_address q=table_address r ->
q=r \/(forall b len,instance_segments q b len ->Y b len)) ->covers_runtime_lookup t bs tx msg owns Y.
Proof.
intros Hp B T W G Cover Ext Bs Ts Msg Class top os fs ws H B1 T1 W1 G1 a At.
assert(Older:lookup_layout_cell bs tx msg((old++fresh)++warm)a ->exists b len,Y b len /\contained_word b len a).
{ intros A;destruct(Cover hp old fresh warm Hp B T W G a A)as(b & len & Xb & C);exists b,len;auto. }
destruct At as[C|[C|[C|(q & b & len & I & Seg & Cell)]]];[apply Older;now left|apply Older;right;now left|apply Older;right;right;now left|].
assert(Origin:exists r,List.In r((old++fresh)++warm) /\table_address q=table_address r).
{ apply in_app_or in I as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(bound_row_address_origin s t bs _ _ _ B B1 Bs q J)as(r & K & E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(bound_row_address_origin s t tx _ _ _ T T1 Ts q J)as(r & K & E);exists r;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ W W1 Msg q J)as(r & K & E);exists r;split;[apply in_or_app;auto|exact E]. }
destruct Origin as(r & J & Eq);destruct(Class r q top J H(proj1(proj1 G1 q I))Eq)as[->|New].
- apply Older;right;right;right;exists r,b,len;auto.
- exists b,len;auto.
Qed.
End Qz17e4.

Module Qz17e5.
Import Qz6a8.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17de Qz1049 Qz17e0 Qz16b0 ProtectedGlobal Qzd65 Qze99 Qz6aa Qzd5d Qzd60 Qz6a5.
Import Qz17e1 Qzed2 Qz10e4.
Import Qz17e2 Qz61c.
Import Qz17e4 Qz171c Qz17d7 Qz1321.
Import Qz8d5 Qz177c.
Lemma lookup_coverage_same_frame {F}(s t:state 64 F)bs tx msg owns X:
state_frame t=state_frame s ->covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros E Cov hp old fresh warm H B T W G.
apply(Cov hp old fresh warm).
- change(heap_ptr_at(state_frame s)hp);rewrite <-E;exact H.
- change(List.Forall2(represents_block_row(state_frame s)bs)(block_rows++[account_index_table]) old);rewrite <-E;exact B.
- change(List.Forall2(represents_block_row(state_frame s)tx)tx_rows fresh);rewrite <-E;exact T.
- change(List.Forall2(represents_block_row(state_frame s)msg)message_access_rows warm);rewrite <-E;exact W.
- eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F)(eq_sym E))|exact(f_equal (@be 64 F)(eq_sym E))|].
intros;exact(f_equal(fun z=>memory z _)(eq_sym E)).
Qed.
Lemma lookup_coverage_ext {F}(s:state 64 F)bs tx msg owns (X Y:word 64->N->Prop):
(forall b len,X b len ->Y b len) ->covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup s bs tx msg owns Y.
Proof. intros Ext C hp os fs ws H B T W G a A;destruct(C hp os fs ws H B T W G a A)as(b & len & Xb & V);exists b,len;auto. Qed.
Theorem account_mark_lookup_coverage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X Y:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->(forall b len,X b len ->Y b len) ->(forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->Y b len) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->covers_runtime_lookup t bs tx msg owns Y.
Proof.
intros owns M (hp & old & fresh & warm & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & B & T & W & Gr & ND & Bounds)
(_ & h0 & parts & records & zones & os & fs & ix & Ptr & Dir & Bt & Tt & Gt & Strong & Rest) Cov Ext Mark Run.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & r & ys & Eq & Slot & Wd & Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R & Apart).
destruct(returning_block_mark s t bs(table_address r)rv (proj1 M) Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & Tab & Key & Val & Body).
assert(Ge:reusable_instance_group en hp owns((old++fresh)++warm)).
{ eapply runtime_group_data_frame;[exact Gr|reflexivity|exact(f_equal (@memaddrs 64 F) Entry)|exact(f_equal (@be 64 F) Entry)|];intros;exact(f_equal(fun z=>memory z _)Entry). }
pose proof(proj1(proj1 Ge r InR))as Re.
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);now rewrite Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Entry).
assert(Keep:forall p size a,88<=w2n p ->24<=size ->w2n p+size<=w2n hp ->
(forall c k,instance_segments r c k ->segment_apart p size c k) ->contained_word p size a ->memory t a=memory s a).
{ intros p size a Low Wide End Sep Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(reusable_set_segment en fin hp r key (n2w 1) ret Re He Max Me Tab Key Val Body p size a Low Wide End);[|exact Cell].
apply(proj1(apart_as_segments(fun c k=>c=p /\k=size)r));[intros c k x len [-> ->] In;exact(Sep x len In)|auto]. }
assert(Record:forall p size a,owns p size ->contained_word p size a ->memory t a=memory s a).
{ intros p size a O C;destruct(Bounds p size O)as(L & K & End);exact(Keep p size a L K End(fun c k S=>Apart p size c k O S)C). }
assert(BsWord:forall off,off+8<=80 ->gas_cell t bs off=gas_cell s bs off).
{ intros off Off;unfold gas_cell;apply(Record bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
refine(lookup_coverage_row_changes s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply BsWord;apply in_app_or in J as[J|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;assert(Off:record_offset sp+8<=72)by(unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity).
unfold gas_cell;apply(Record tx 72);[left;left;right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
unfold gas_cell;apply(Record fence(w2n first-w2n fence));[left;right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(table_address p=table_address r))as[Same|Different].
+ right;destruct(row_binding_member t bs _ _ account_index_table Bt Member)as(us & row & vs & Er & SlotT & _).
assert(Old:List.In row os)by(rewrite Er;apply in_elt).
assert(Rt:instance_ready t h0 row)by(apply Strong;[apply in_or_app;auto|auto]).
pose proof(proj2 Slot)as S0;pose proof(proj2 SlotT)as S1;change(gas_cell s bs 72=Word(table_address r))in S0;change(gas_cell t bs 72=Word(table_address row))in S1.
assert(EqR:q=row)by(apply(reusable_address_unique t top h0 q row Q(fresh_instance_is_reusable t h0 row Rt));rewrite BsWord in S1 by lia;congruence).
subst q;exact(Mark h0 row Ptr Rt S1).
+ left;apply(unchanged_row_header_identity s t hp top p q (proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:instance_segments p(table_address p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base & Width & Stride & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride _ _ Header)as(L & Size & End).
apply(Keep (table_address p)88);try assumption.
intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence) _ _ c k Header S).
Qed.
End Qz17e5.

Module Qz17e6.
Import Qz1395.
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
Import Qz15b1 Qz1396 Qz8c5 Qzc0c Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz1783 Qz17b5 Qz17b8 Qz17c6.
Import Qz6a5 Qzd60 Qze99 Qzf0d Qz15ba.
Import Qz171d Qz171c Qz16ad Qz1321.
Import ListNotations.
Theorem account_vector_retains_lookup_coverage {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
forall X,covers_runtime_lookup u bs tx msg owns X ->covers_runtime_lookup z bs tx msg owns X.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
destruct Input as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit0 & Rest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build (reached_trans _ _ _ _ _ _ Scan At) Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key))as(stop & more & rs & zs & Grow & Step & End & Keep).
intros X Cover;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_coverage_return u z bs tx msg fence first hp stop owns X Runtime H (proj1 Grow) Dom Byte Cover).
intros os fs ws Block Tr Warm Gr.
assert(Part:forall r,List.In r(os++fs) ->reusable_instance_ready u hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(Eb:old=os).
{ apply(reusable_bound_rows_agree u hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|apply Part;apply in_or_app;now left]. }
assert(Et:fresh=fs).
{ apply(reusable_bound_rows_agree u hp hp tx _ _ _ T Tr);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_intror I))))|apply Part;apply in_or_app;now right]. }
subst os fs;intros a [C|[C|[C|(r & base & len & I & Seg & C)]]].
- exact(Keep bs 80 a(proj1 Regions)C).
- exact(Keep tx 72 a(proj1(proj2 Regions))C).
- exact(Keep msg 176 a(proj1(proj2 Heat))C).
- apply(Keep base len a);[|exact C]. apply in_app_or in I as[Early|Hot];[exact(Sep r Early base len Seg)|].
exact(catalog_bound_warm_rows u hp parts records zones msg (proj2 Heat) ws Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r Hot base len Seg).
Qed.
End Qz17e6.

Module Qz17e7.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Definition account_scan_workspace {F}(s:state 64 F)(bs tx buf arr msg:word 64) owns X :=
protected_account_read_mark s bs tx X /\ X buf 64 /\ X (n2w 88)(w2n arr+128-88) /\ account_index_tables_covered s bs X /\ covers_runtime_lookup s bs tx msg owns X.
Lemma account_workspace_frame {F}(s t:state 64 F)bs tx buf arr msg owns X:
state_frame t=state_frame s ->account_scan_workspace s bs tx buf arr msg owns X ->account_scan_workspace t bs tx buf arr msg owns X.
Proof. intros E (Mk & Buf & P & C & Look);exact(conj(protected_account_read_mark_frame s t bs tx X E Mk)(conj Buf(conj P(conj(account_index_covered_frame s t bs X E C)(lookup_coverage_same_frame s t bs tx msg owns X E Look))))). Qed.
End Qz17e7.

Module Qz17e8.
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
Theorem registered_account_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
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
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(registered_indexed_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(registered_scan_packet_view en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(bound_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words).
split;[exact(registered_scan_tables_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End Qz17e8.

Module Qz17e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Import Qzcef Qz8d7 Qz600 Qz3b1 Qz3ac Qz333 Qz5bf.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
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
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.

Import Qz332.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import Qz608 Qzab1 Qz329.
Import Qzab2 Qz698 Qz697 Qz414 Qz416 Qz378 Qz7 Qz491 Qz48e Qz48f Qz473.
Import list.
Import extra.
Import Qzab3 Qzcef Qz173 Qzd4.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz1e Qze3 Qz18 Qz3b3 Qz382 Qz1 Qz9d Qz378 Qz62d.
Import Qz4f Qzcf1 Qz3de Qzbcc Qz5d5 Qz330 Qzbce Qzcfc Qz630 Qzab1.
Import Qzd0e Qzd03 Qzaa6 Qz479 Qzab4 Qz4a2 Qz1da Qz23 Qzd0f Qz621 Qz63 Qz4a Qz159 Qz450.
Import SourceSemantics.
Import Qzaa9 Qz321 Qz63 Qz473 Qze3 Qzaa2 Qzd06 Qz491.


Import Qz600 Qz5bf Qz5f7 Qz630.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz4a.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz8d6.
Import Qz3ba Qz3b8 Qz8cc Qz8c5.
Import Qz616 Qz56 Qz4f5 Qzab4 Qz17a Qz60c Qz479 Qz31e Qze1 Qz55 Qz17b Qz61c.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import Qz173 Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qz8e9 Qzab6 Qzaac Qz2ac Qzaa6 Qzaa7 Qz3b7.
Import Qz5d5.

Import Qz8d7 Qz8dd Qz8d8 Qz17c.
Import Base.
Import Qze2e Qz11ce Qz11c8 Qzc0d Qz889 Qz8e9 Qz8d7 Qzc54 Qz31b Qz5d5 Qz3ab Qz17c Qz318 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz44f Qz927 Qzc3e Qze30.
Import Qzab2.
Import panLang.

Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).
(* ---- adapted from WitnessFreshDestination ---- *)
Local Transparent evaluate guest_table guestAst.










Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma witness_sole_parent_sr {F} mark parent (wrapper u:state 64 F)q:
sole_parent mark parent ->excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root_read=true ->
mark root_read=false ->collect_sites(immediate_mark mark)root_read=[] ->code wrapper=guest_table ->
reached root_read wrapper q u ->mark q=true ->
exists x,reached root_read wrapper parent x /\child_run parent x q u.
Proof.
intros ((D & P) & Only & _) Good Off Empty C At Mark.
destruct(reached_incoming mark _ _ D P root_read wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Visit Here)as I.
unfold guest_sites in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map (collect_decl(immediate_mark mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma witness_fresh_destination_sr {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=packet_alloc_bind name n seq in
sole_parent mark seq ->sole_parent seqmark bind ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root_read=true ->
excludes_site(disallowed_parent seqmark(immediate_mark seqmark))(fun _=>true)root_read=true ->
mark root_read=false ->seqmark root_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(excluded_entry allocmark Qz3ad.writer_family)(functions guestAst)=true) ->
collect_sites(immediate_mark mark)root_read=[] ->collect_sites(immediate_mark seqmark)root_read=[] ->output_tail_floor_check root_read=true ->
tail<>call ->function_body guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached root_read wrapper call caller ->
exists dst,has_word caller name dst /\w2n base<=w2n dst /\w2n dst+n<=w2n heap_limit.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(witness_sole_parent_sr mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(witness_sole_parent_sr seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(observed_output_floor allocmark root_read wrapper en bind (w2n base) Table C FloorCheck (ex_intro _ base (conj Base (conj (N.le_refl _) Limit))) Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(path_code _ _ C _ _ Alloc)as Ce.
unfold bind,packet_alloc_bind in Step;inversion Step;subst;
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(heap_ptr_at en dst)in Old;unfold heap_ptr_at in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Theorem hash_buffer_after_witness_entry_sr {F}(wrapper caller:state 64 F)base:
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached root_read wrapper account_hash caller ->
exists dst,has_word caller(strlit "h")dst /\w2n base<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
apply(witness_fresh_destination_sr wrapper caller base account_hash hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem decoded_account_after_witness_entry_sr {F}(wrapper caller:state 64 F)base:
code wrapper=guest_table ->heap_ptr_at wrapper base ->
w2n base<=w2n heap_limit ->reached root_read wrapper decode_call caller ->
exists dst,has_word caller(strlit "a")dst /\w2n base<=w2n dst /\w2n dst+56<=w2n heap_limit.
Proof.
apply(witness_fresh_destination_sr wrapper caller base decode_call decode_tail (strlit "a")56 decode_site decode_seq_mark decode_bind_mark);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.

(* ---- adapted from WitnessHashWriter ---- *)
Local Transparent evaluate guest_table guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque guest_table.


Local Opaque guest_table.











Open Scope N_scope.



























Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.






Example only_witness_hash_sr:forallb(excluded_entry other_dispatch_hash dispatch_member)(functions guestAst)=true /\excludes_site other_dispatch_hash dispatch_member root_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site_sr {F}(en s:state 64 F)p args:code en=guest_table ->reached root_read en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_witness_hash_sr) _ _ _ _ C (proj2 only_witness_hash_sr) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Theorem witness_hash_older_cell_sr {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root_read en ->
heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n addr+8<=w2n base ->
w2n sponge_frontier<=w2n addr ->calls_here p(strlit "keccak256")args ->
preserves_invocation root_read en (tracked_word addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=word_points_to addr initial).
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site_sr en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(hash_buffer_after_witness_entry_sr en s base (path_code _ _ (proj1 M) _ _ Root) Hp HiBase At)as(out & Out & Fresh & Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.

(* ---- adapted from WitnessDecoderWriter ---- *)
Local Transparent evaluate guest_table guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque guest_table.


Local Opaque guest_table.











Open Scope N_scope.



























Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.






Theorem witness_decoder_output_sr {F}(start wrapper s:state 64 F) base p args b ls rt:
code start=guest_table ->reached Qz1e.entry_call start root_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->reached root_read wrapper p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,has_word(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n base<=w2n dst /\ w2n dst+56<=w2n heap_limit.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(reached_trans _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:decode_site p=true) by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl C At Mark)as ->.
destruct(decoded_account_after_witness_entry_sr wrapper s base (path_code _ _ C _ _ Wrapper) Hp Fit Within)as(dst & A & Low & End).
cbn[calls_here]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a"))) with (FLOOKUP(locals s)(strlit "a")) in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal (fun opt=>match opt with Some (_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end)) in Lookup.
symmetry;exact Lookup.
Qed.

Theorem witness_decoder_arenas_sr {F}(start wrapper s:state 64 F) base lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start root_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->
reached root_read wrapper decode_call s ->lower<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:guest_arenas s).
{ refine(paired_source_arena decode_site start s decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl (reached_trans _ _ _ _ _ _ Wrapper Within) Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(observed_output_floor decode_site root_read wrapper s decode_call (w2n base) decoder_call_allocations (path_code _ _ (proj1 M) _ _ Wrapper) ltac:(vm_compute;reflexivity) (ex_intro _ base (conj Hp (conj (N.le_refl _) Fit))) Within eq_refl)as(h & H & L & _).
destruct A as(hp & fp & sp & V & O);destruct V as(Ptr & Fp & Sp).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem witness_decoder_older_cell_sr input ctxt s0 k (en last:state 64 _) base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
calls_here site(strlit "decode_account_from_leaf")args ->
preserves_invocation root_read en (tracked_word a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
destruct(witness_decoder_output_sr start en u base site args b ls rt (proj1 M) Root Hp Hi Visit Here Enter)as(out & Out & Low & End).
assert(Mat:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mat)as ->.
pose proof(reached_exit_clock _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas_sr start en u base lower M (declaration_base _ _ _ D) U P Root Hp Hi Visit ltac:(lia))as(h & fp & sc & Ptr & Ord & Floor).
assert(Cell:memory t a=memory u a).
{ refine(older_decoder_flow start u t decode_call args b ls rt r a out M (declaration_base _ _ _ D) All Here Enter (installed_root_constants input ctxt s0 k D) Out ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) _ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold tracked_word in *;rewrite Cell;exact Prior.
Qed.

(* ---- adapted from WitnessCodeRow ---- *)
Local Transparent evaluate guest_table guestAst.








Open Scope N_scope.
Local Opaque evaluate guest_table.











Definition witness_writer_sr f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition witness_buffer_sr f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check_sr:invariant_check pure_statement(call_frame_check witness_writer_sr witness_buffer_sr 16 16)root_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition ws_names_sr:=Eval vm_compute in grow_preparation 14 [strlit "ws_get_account_optional"].
Definition ws_member_sr f:=existsb(fun g=>bool_decide(f=g))ws_names_sr.


Definition witness_word_sites_sr {F}(s:state 64 F)(a:word 64):=
(forall p f args,witness_writer_sr f=true ->calls_here p f args ->
preserves_invocation root_read s (tracked_word a(memory s a))p f args) /\
(forall p st f args b ls rt,reached root_read s p st ->calls_here p f args ->witness_buffer_sr f=true ->
Qz81.entry_call st f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock st))a).
Lemma witness_word_kept_sr {F}(s t:state 64 F)a rv:code s=guest_table ->witness_word_sites_sr s a ->
evaluate(root_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C (Sem & Spatial) Run.
assert(P:preserves_phrase root_read s (tracked_word a(memory s a))root_read).
{ apply(invariant_check_sound root_read s (tracked_word a(memory s a)) (tracked_word_frame a (memory s a)) pure_statement (call_frame_check witness_writer_sr witness_buffer_sr 16 16));[| |exact witness_row_check_sr].
- intros q Pure u o z Site In E _;apply(tracked_word_frame a (memory s a) u z);[|exact In].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) q Pure u z o (path_code _ _ C _ _ Site) E).
- intros p f args Good Here;exact(checked_call_frame witness_writer_sr witness_buffer_sr 16 root_read s a C (memory s a) Sem Spatial 16 p f args Good Here). }
exact(P s _ t (reached_root _ _) eq_refl Run I).
Qed.



(* ---- adapted from WitnessReturnCodeRow ---- *)
Local Transparent evaluate guest_table guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque guest_table.


Local Opaque guest_table.











Open Scope N_scope.


















Lemma witness_key_args_sr {F}(en s:state 64 F) p args:
code en=guest_table ->reached root_read en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy dispatch_member (proj1 dispatch_key_arguments)
root_read en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma witness_nibble_frame_sr {F}(en s:state 64 F) site args b ls rt buf addr:
code en=guest_table ->reached root_read en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz81.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)nibble_key=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here (vs & A & L & Tick) Buf Floor;pose proof(witness_key_args_sr en s site args C At Here)as ->.
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in Buf.
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qz17c.entry_ok nibble_key ws_member_sr)(functions guestAst)=true /\keeps_key nibble_key ws_member_sr root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Theorem initialized_witness_word_sr input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->witness_word_sites_sr en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
split.
- intros p f args Sem Here;unfold witness_writer_sr in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+ exact(witness_hash_older_cell_sr start en base a p args (memory en a) M (declaration_base _ _ _ D) Root Hp Limit Room Sponge Here).
+ exact(witness_decoder_older_cell_sr input ctxt s0 k en last base a lower result p args (memory en a) D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member_sr (proj1 witness_nibble_key_sr) _ _ _ _ C (proj2 witness_nibble_key_sr) At))as K.
apply(witness_nibble_frame_sr en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.



(* ---- adapted from ReturningAccountWitnessCache ---- *)
Local Transparent evaluate guest_table guestAst.










Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")outside_state_init root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys root_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at en base ->w2n hp<=w2n base<=w2n heap_limit ->
witness_cache_after_workspaces start ws ->witness_storage_cache en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,heap_ptr_at last stop /\ w2n base<=w2n stop<=w2n heap_limit /\ witness_storage_cache last stop ws item /\
(forall lo hi,protected_witness_forest en ws hp lo hi ->protected_witness_forest last ws hp lo hi) /\
witness_older_frame start en last hp.
Proof.
intros D start Sys Visit Prior Saved H (Fit & Max) Workspace Cache Run Time.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(initialized_system_nibble_origin input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(returning_marked_heap_floor root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (root_read,en) Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:witness_older_frame start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr (Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(witness_word_kept_sr en last addr ret Ce);[|exact Run].
exact(initialized_witness_word_sr input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia) Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(witness_cache_word_frame en last hp stop ws item Cache ltac:(lia) Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(protected_witness_forest_frame en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qz17e9.

Module Qz17ea.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz17e9.
Example witness_registration_names:forallb(fun key=>forallb(Qz17c.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode (warm:bool) body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (bytes:N) nib rv (owns:word 64->N->Prop):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity) _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(registered_interval_by_mode warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix (path_mapped _ _ _ _ M At) Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
Qed.

Theorem account_witness_registered_owned input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) nib rv (owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply (account_witness_mode true after_block_read);now left. Qed.

Theorem account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(account_witness_registered_owned input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
Qed.
End Qz17ea.

Module Qz17eb.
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
Import Qz17e8 Qzcdb Qz8d7.
Theorem registered_prior_account {F} root (start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->reached root start block_lookup_tail s ->Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
(forall u v r,reached root start after_block_read u ->Tables u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->Tables v) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Tables t.
Proof.
intros owns Tables M At Init Arg Slot Row Witness Run.
assert(Transfer:forall u v:state 64 F,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(block_lookup_frame_reached_read root start s t addr ret At (proj1 M) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(Transfer s t Eq Init).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Se:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(Ie:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me (Transfer s en Entry Init) In Se Ie Exec)as(Tf & _).
exact(Transfer last t Exit(Witness before last ret Visit (Transfer fin before Next Tf) RunW)).
Qed.
End Qz17eb.

Module Qz17ec.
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
Import Qz8f2.
Import Qzfe0 Qz1c3 Qzce7.
Local Transparent guest_table.
Import Qze2e Qz927.
Theorem output_descendant_nibble_origin input ctxt s0 k init en p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init init ->reached output_init init p en ->
FLOOKUP(globals en)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key.
Proof.
intros D start Init At.
assert(C:code start=guest_table)by(change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)).
destruct output_workspace_checks as(_ & _ & _ & Closed & Root & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Root Bad Init)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (path_code _ _ C _ _ Reach) Stable (reached_trans _ _ _ _ _ _ Sub At))).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Reach).
Qed.
End Qz17ec.

Module Qz17ed.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Import Qz1780 Qz178b Qz1787 Qzefe.
Theorem registered_block_set_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->List.In spec(block_rows++[account_index_table]) ->gas_cell s bs(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->index_message_separation t msg.
Proof.
intros owns (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Stable Member Slot M T K V Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
destruct(row_binding_member s bs _ _ spec Bl Member)as(xs & q & ys & Eq & (_ & Field) & Fmt & Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Qr:reusable_instance_ready s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(reusable_set_segment s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_memory_frame s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _) Name (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L & Size & End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:old=os)by(apply(reusable_bound_rows_agree s hp hp bs _ _ _ Bl Br);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]).
apply in_or_app;left;apply in_or_app;left;rewrite <-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End (proj1(apart_as_segments owns q)(proj2(proj1 Gr q BoundQ)) _ _ Interval));unfold contained_word in *;lia.
- intros b k a Seg Cell;destruct Ready as(L & W & Wide & Live).
destruct(table_contents_segments s hp _ _ _ _ Live L Wide b k Seg)as(Lb & Min & End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(apart_as_segments(instance_segments index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs)))) Is);[right|left];assumption.
- exact(block_set_keeps_warm_rows s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))).
Qed.
End Qz17ed.

Module Qz17ee.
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
Import Qz17ed Qz170b Qz1782.
Theorem registered_read_mark_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
index_message_separation t msg.
Proof.
intros owns M Inv Stable Addr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
apply(index_separation_same_frame fin t msg Exit).
exact(registered_block_set_separation en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table _ addr (n2w 1) rv Ie (index_separation_same_frame s en msg Entry Stable) Member D Me T K V Body).
Qed.
End Qz17ee.

Module Qz17ef.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz170b Qz17df.
Theorem account_witness_index_separation input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->index_message_separation en msg ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
index_message_separation last msg.
Proof.
intros owns D start At Nib lo L F I U P Inv Before HiBuf Stable Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(registered_index_separation_frame en last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp lo Inv Stable Hp (N.le_refl _) L I Before HiBuf _ Dom Byte _).
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
- intros a Low End _;exact(Old a Low End).
Qed.
End Qz17ef.

Module Qz17f0.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz170b Qz17df.
Import Qz15b8 Qze99 Qzed2 Qz6a5 Qz1 Qzd4 Qz4a Qz6a4 Qzd60.
Theorem account_witness_scan_fields input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
scan_table_descriptor_words en last tx /\forall b len a,owns b len ->contained_word b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
split.
- split.
+ unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros aw Slot off InOff;set(peer:=Build_record_table 16 20 24 32).
destruct(row_binding_member en tx _ _ peer Tr ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & W & Stride).
change(gas_cell en tx 16=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V & Wd & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
destruct(reusable_table_contents_segments en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B [L0 E] Lo;destruct(Bounds b len B)as(_ & _ & End);apply Old;lia.
Qed.
End Qz17f0.

Module Qz17f1.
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
Import Qz178d Qz15b8.
Theorem registered_read_mark_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
scan_table_descriptor_words s t tx /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
destruct(block_set_scan_field_words en fin bs pl rows n bo arr tx log buf msg fence first packet stop account_index_table _ addr (n2w 1) rv Member D T K V Me (proj1 Ie) Body)as((Aw & Fields) & Kept).
split.
- split.
+ change(gas_cell(state_frame t)tx 16=gas_cell(state_frame s)tx 16);rewrite Exit,<-Entry;exact Aw.
+ intros aw AwSlot off I;change(gas_cell(state_frame t)aw off=gas_cell(state_frame s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(gas_cell(state_frame en)tx 16=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qz17f1.

Module Qz17f2.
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
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz17ea Qz17ce Qz1783 Qz17b5 Qz11b8 Qz111f Qz17dd Qz1180 Qz17cf Qz17cd Qz11b3 Qz11b7.
Theorem account_witness_registered_storage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) out prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X en dir out) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X last dir out).
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Run Time.
pose proof(registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv (proj1 Me) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold heap_ptr_at in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key) _ _ Run)as Gl.
refine(register_storage_after_physical_frame X origin en last hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Me AT (ex_intro _ next(conj Hn(conj Align Grow))) _ Dom Byte Gl Final).
assert(Lower:catalog_address_floor dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
intros b len a Phys Cell0;pose proof(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones out lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(_ & _ & End).
apply(witness_word_kept en last a rv (proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max ltac:(unfold contained_word in Cell0;lia) Nib);unfold lo,contained_word in *;try assumption;lia.
Qed.
End Qz17f2.

Module Qz17f3.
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

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Local Abbreviation setter := (function_body guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key union_member)(functions guestAst) &&
keeps_key key union_member setter)[strlit "bs";strlit "ts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz17d3.
Theorem bound_block_insert_origin {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp top r q,heap_ptr_at s hp /\heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\instance_ready s hp r /\instance_ready t top q /\table_address r=dst /\table_address q=dst /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros owns M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin Tin Width D S Row ArgD Key Val Run.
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
assert(SourceMember:List.In source(pre++target::tail))by(exact(proj2(middle_members pre tail target source)(or_intror Peer))).
destruct(indexed_peer_query s hp owns (pre++tail) target source key (proj1(proj1 Gr source SourceMember))Peer ltac:(congruence) ltac:(congruence))as(Fit & Q).
destruct(mixed_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
exists hp,top,target,(replace_arrays target arrays).
exact(conj Ptr(conj P(conj Al(conj Span(conj Rq(conj Ready(conj (eq_sym Di)(conj (eq_sym Di) Origin)))))))).
Qed.
End Qz17f3.

Module Qz17f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17f3 Qz1787 Qz178c Qz6aa Qz1458 Qzefe.
Theorem registered_block_insert_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X s dir out) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->table_address r=dst ->forall c k,instance_segments r c k ->X c k) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership Y t dir out) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\exists top q,heap_ptr_at t top /\instance_ready t top q /\table_address q=dst /\forall b len,instance_segments q b len ->Y b len.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Run.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(registered_indexed_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(bound_block_insert_origin s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
assert(E:hp=h)by(unfold heap_ptr_at in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(row_binding_member s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(reusable_address_unique s hp hp r item(fresh_instance_is_reusable s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(gas_cell s bs(record_offset br)=Word(table_address item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run)).
split.
- refine(register_storage_after_physical_growth X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr M AT (ex_intro _ top(conj Hit(conj A Grow))) _ Dom Byte Names Final (fun top T=>read_mark_regions_extend s t hp top X H T)).
intros b len a Phys Cell0;destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b len Phys)as(L & Width0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Width0 End);[|exact Cell0].
apply(proj1(apart_as_segments(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size (-> & ->) Piece;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out p size Group AT Dir (Cov hp r H Ready Id p size Piece)(Sep r InR p size Piece) b len Phys).
- split;[exact W|]. exists top,q;refine(conj Hit(conj New(conj IdT _))).
exact(read_mark_relocated_segments s t hp top X r q H Hit New (eq_trans IdT(eq_sym Id)) Origin(Cov hp r H Ready Id)).
Qed.
End Qz17f4.

Module Qz17f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17f3 Qz178c Qz6aa Qz1458 Qzefe.
Import Qz17f4 Qz8d5.
Import Qzed2 Qz10e1 Qz1787 Qz10e8.
Theorem account_mark_keeps_builder_index {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
forall h r,heap_ptr_at t h ->instance_ready t h r ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r)) ->
exists hp,heap_ptr_at s hp /\instance_ready s hp r /\FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)).
Proof.
intros owns M Plain Addr Run top row Pt Rt EndName.
pose proof(proj1 Plain)as(h0 & os & fs & ws & Hh & Al & Max & BL & TL & MF & Fst & Limit0 & Bs & _).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & Heat & IX).
assert(E:hp=h0)by(unfold heap_ptr_at in H,Hh;rewrite H in Hh;now injection Hh);subst h0.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Old:List.In q old)by(rewrite Eq;apply in_elt).
pose proof(Strong q InQ (or_introl Old))as Rq.
destruct(returning_block_mark s t bs (table_address q) rv (proj1 M) Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & Tab & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);now rewrite Entry).
assert(Re:instance_ready en hp q)by(change(instance_ready(state_frame en)hp q);rewrite Entry;exact Rq).
assert(Index:instance_ready en hp ix)by(change(instance_ready(state_frame en)hp ix);rewrite Entry;exact Ready).
assert(Names:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false)).
{ change(FLOOKUP(globals(state_frame t))(builder_index_name false)=FLOOKUP(globals(state_frame s))(builder_index_name false)).
rewrite Exit,<-Entry;apply(block_set_names en fin ret Me Body);cbn;tauto. }
rewrite Names,Name in EndName;injection EndName as Id.
assert(Away:apart_from(instance_segments ix)q).
{ apply apart_instances;intros b len c k S I;exact(IXapart b len c k (or_intror(or_intror(ex_intro _ q(conj InQ S))))I). }
assert(Kp:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address ix)off=gas_cell s(table_address ix)off).
{ intros off O;change(gas_cell(state_frame t)(table_address ix)off=gas_cell(state_frame s)(table_address ix)off);rewrite Exit,<-Entry.
set(tab:=table_address ix);assert(Seg:instance_segments ix tab 88)by(left;auto).
destruct(fresh_instance_is_reusable en hp ix Index)as(L & W0 & Wide & Live);destruct(reusable_table_contents_segments en hp _ _ _ _ Live L Wide tab 88 Seg)as(Low & Size & End).
unfold gas_cell;apply(reusable_set_segment en fin hp q key (n2w 1) ret (fresh_instance_is_reusable en hp q Re) Pe Max Me Tab K V Body tab 88 _ Low Size End (proj1(apart_as_segments _ _)Away _ _ Seg)).
assert(off+8<=88)by(cbn in O;lia);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(D:read_table_instance t(table_address ix)=read_table_instance s(table_address ix))by(unfold read_table_instance,read_table_word;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:row=ix)by(rewrite <-(read_reusable_instance t top row(fresh_instance_is_reusable t top row Rt)),<-Id,D;exact(read_reusable_instance s hp ix(fresh_instance_is_reusable s hp ix Ready))).
subst row;exists hp;auto.
Qed.
End Qz17f5.

Module Qz17f6.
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
Import Qz10e9 Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz17ea Qz17ce Qz1783 Qz17b5 Qz11b8 Qz111f Qz17dd Qz1180 Qz17cf Qz17cd Qz11b3 Qz11b7.
Import Qzed2 Qze99 Qz10e4 Qzc09 Qz107e.
Lemma read_instance_older_words {F}(s t:state 64 F)(lo:N)(hp tab:word 64):
lo<=w2n tab ->w2n tab+88<=w2n hp ->
(forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->
read_table_instance t tab=read_table_instance s tab.
Proof.
intros Low End Keep;assert(Fields:forall i,i+8<=88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold read_table_instance,read_table_word;repeat rewrite Fields by lia;reflexivity.
Qed.
Theorem account_witness_keeps_builder_index input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall h r,heap_ptr_at last h ->instance_ready last h r ->FLOOKUP(globals last)(builder_index_name false)=Some(ValWord(table_address r)) ->
exists hp,heap_ptr_at en hp /\instance_ready en hp r /\FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address r)).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest).
pose proof Runtime as(heap & os & fs & ws & Hh & A & Max & _).
assert(E:heap=hp)by(unfold heap_ptr_at in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
rewrite(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run)in NameT.
change(FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address r)))in NameT.
rewrite Name in NameT;injection NameT as Eq.
assert(End:w2n(table_address ix)+88<=w2n hp)by(exact(proj2(instance_span en hp ix _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in *;try assumption;lia. }
assert(Er:r=ix)by(rewrite <-(read_reusable_instance last h r(fresh_instance_is_reusable last h r R)),<-Eq, (read_instance_older_words en last lo hp (table_address ix) ltac:(lia) End Old);exact(read_reusable_instance en hp ix(fresh_instance_is_reusable en hp ix Ready))).
subst r;exists hp;auto.
Qed.
End Qz17f6.

Module Qz17f7.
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
Import Qz10e9 Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz17ea Qz17ce Qz1783 Qz17b5 Qz11b8 Qz111f Qz17dd Qz1180 Qz17cf Qz17cd Qz11b3 Qz11b7.
Import Qzed2 Qze99 Qz10e4 Qzc09 Qz107e.
Import Qz17f6 Qzd60 Qz6a5 Qzf0d Qz6aa.
Theorem account_witness_keeps_block_index input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall h r,heap_ptr_at last h ->instance_ready last h r ->gas_cell last bs 72=Word(table_address r) ->
exists hp,heap_ptr_at en hp /\instance_ready en hp r /\gas_cell en bs 72=Word(table_address r).
Proof.
intros owns D start At Nib lo L F I U P Init Run Time h r H R NameT.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest).
pose proof Runtime as(heap & os & fs & ws & Hh & A & Max & _).
assert(E:heap=hp)by(unfold heap_ptr_at in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in *;try assumption;lia. }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q old)by(rewrite Eq;apply in_elt);assert(InAll:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InAll (or_introl InQ))as Rq;pose proof(proj2 Slot)as Field;change(gas_cell en bs 72=Word(table_address q))in Field.
destruct Runtime as(heap0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(E:heap0=hp)by(unfold heap_ptr_at in Ptr0,Ptr;rewrite Ptr in Ptr0;now injection Ptr0);subst heap0.
assert(Kept:gas_cell last bs 72=gas_cell en bs 72)by(unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(EqR:table_address q=table_address r)by congruence.
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx (n2w 88)(w2n bs+80-88)).
{ left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(proj2(proj1 G q InAll) _ _ _ _ Own Seg)as Away;change(88+(w2n bs+80-88)<=w2n(table_address q) \/w2n(table_address q)+88<=88)in Away.
assert(End:w2n(table_address q)+88<=w2n hp)by(exact(proj2(instance_span en hp q _ _ Rq Seg))).
assert(Er:r=q)by(rewrite <-(read_reusable_instance last h r(fresh_instance_is_reusable last h r R)),<-EqR, (read_instance_older_words en last lo hp (table_address q) ltac:(pose proof(proj1 Rq);unfold sourceBase in *;lia) End Old);exact(read_reusable_instance en hp q(fresh_instance_is_reusable en hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qz17f7.

Module Qz17f8.
Import Qzd65.
Import Qz1395.
Import Base Classical.
Import words.
Import panSem.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz1783 Qz17b5 Qz111f Qze97 Qze99 Qz6a5 Qzf0d Qz6a4 Qz8c5 Qzc0c Qzd60 Qzed2 Qz159 Qz378 Qz670 Qze96 Qzc06 Qzc08 Qz184 Qz153 Qzd4 Qz1 Qz4f Qz1102 Qz1104 Qz17a3.
Open Scope N_scope.

Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qz10e4 Qzd5d Qz171c Qz1321.
Import Qz15c5 Qzd5b Qz6a8 Qz6aa Qz6a6.
Import Qz171d.
Theorem lookup_coverage_outside_buffer {F}(s t:state 64 F)bs tx msg fence first owns buf (X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros R Buf Low High Dom Byte Keep Cov.
pose proof R as(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Rest).
apply(lookup_coverage_return s t bs tx msg fence first hp hp owns X R H (N.le_refl _) Dom Byte Cov).
intros old fresh warm B T W Gr a [C|[C|[C|(r & b & len & I & S & Cell)]]];apply Keep;unfold contained_word in *;try lia.
pose proof(proj2(proj1 Gr r I)buf 64 b len Buf S);unfold segment_apart in *;lia.
Qed.
Theorem lookup_coverage_above_workspace {F}(s t:state 64 F)bs tx msg fence first owns lo (X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->owns (n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros R Prefix Low Dom Byte Keep Cov.
pose proof R as(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Rest).
apply(lookup_coverage_return s t bs tx msg fence first hp hp owns X R H (N.le_refl _) Dom Byte Cov).
intros old fresh warm B T W Gr a [C|[C|[C|(r & b & len & I & S & Cell)]]];apply(Keep hp H);unfold contained_word in *;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live);destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Stride b len S)as(L & Size & End);try lia.
pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len Prefix S)as Away;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qz17f8.

Module Qz17f9.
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
Import Qz10e9 Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz17ea Qz17ce Qz1783 Qz17b5 Qz11b8 Qz111f Qz17dd Qz1180 Qz17cf Qz17cd Qz11b3 Qz11b7.
Import Qzed2 Qze99 Qz10e4 Qzc09 Qz107e.
Import Qz17f6 Qzd60 Qz6a5 Qzf0d Qz6aa.
Import Qz17f8 Qz171c Qz17de Qz1049 Qz74.
Theorem account_witness_keeps_lookup_coverage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall X,covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup last bs tx msg owns X.
Proof.
intros owns D start At Nib lo L F I U P Init Run Time X Cover.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest).
pose proof Runtime as(heap & os & fs & ws & Hh & A & Max & _).
assert(E:heap=hp)by(unfold heap_ptr_at in Ptr,Hh;rewrite Ptr in Hh;now injection Hh);subst heap.
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End0;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Ptr Max End0 Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(lookup_coverage_above_workspace en last bs tx msg fence first owns lo X Runtime _ L Dom Byte _ Cover).
- left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- intros h H a Lo End;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exact(Old a Lo End).
Qed.
Theorem account_index_key_lookup_coverage {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros owns Piece M K Low Hi T Run Cov.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi T Run)as(_ & _ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(lookup_coverage_outside_buffer s t bs tx msg fence first owns buf X (proj1 T) _ Low Hi Dom Byte Words Cov).
left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia].
Qed.
End Qz17f9.

Module Qz17fa.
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
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Import Qz170b Qz1782 Qz17ee Qz17e8 Qz17ef Qz177c Qzcdb.
Import Qz17f0 Qz17f1 Qz15b8.
Import Qz17f2 Qz17b5 Qz1783 Qzc08 Qz670 Qz159.
Import Qz17f5 Qz17f6 Qz17f7 Qz107e.
Definition builder_index_origin {F}(s t:state 64 F):=
forall h r,heap_ptr_at t h ->instance_ready t h r ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r)) ->
exists hp,heap_ptr_at s hp /\instance_ready s hp r /\FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)).
Lemma builder_index_origin_trans {F}(s u t:state 64 F):
builder_index_origin s u ->builder_index_origin u t ->builder_index_origin s t.
Proof. intros A B h r H R N;destruct(B h r H R N)as(p & P & Q & T);exact(A p r P Q T). Qed.
Lemma builder_index_origin_frame {F}(s t:state 64 F):state_frame t=state_frame s ->builder_index_origin s t.
Proof.
intros E hp r P R Name;exists hp;split;[change(heap_ptr_at(state_frame t)hp)in P;now rewrite E in P|split;[change(instance_ready(state_frame t)hp r)in R;now rewrite E in R|change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address r)))in Name;now rewrite E in Name]].
Qed.
Definition block_index_covered {F}(s:state 64 F)bs (X:word 64->N->Prop):=
forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len.
Lemma block_index_covered_frame {F}(s t:state 64 F)bs X:state_frame t=state_frame s ->block_index_covered s bs X ->block_index_covered t bs X.
Proof. intros E Old h r H R S;apply(Old h r);[change(heap_ptr_at(state_frame t)h)in H;now rewrite E in H|change(instance_ready(state_frame t)h r)in R;now rewrite E in R|change(gas_cell(state_frame t)bs 72=Word(table_address r))in S;now rewrite E in S]. Qed.
Import Qz17e5 Qz17f9 Qz171c.
End Qz17fa.

Module Qz17fb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11de Qz17d6 Qz17d4 Qz17d5 Qzd5a Qzc08 Qz11b4 Qz11b7 Qz11b8 Qz11dc Qz11dd Qz11db Qz1104 Qz670 Qzc06 Qz10e4 Qze97 Qz11bd Qz107e Qze99 Qz159 Qz4f.

Open Scope N_scope.
Definition initial_physical_storage_index {F}(s:state 64 F)dir buf packet :=
exists hp ix,heap_ptr_at s hp /\FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready s hp ix /\
forall b len,instance_segments ix b len ->
w2n dir<=w2n b /\w2n b+len<=w2n buf /\first_beacon_physical_regions s dir buf packet b len.

Theorem slab_storage_index_physical_regions {F}(s:state 64 F) prior dir buf packet:
slab_joint prior buf dir buf s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->
w2n buf<=w2n packet ->initial_physical_storage_index s dir buf packet.
Proof.
intros(hp & acc & ks & ns & ord & half & ix & H & A & FH & Hi & PB & GA & Base & AT & AS & GI & Width & Ready & Span & Sep) Name Low.
rewrite Name in GA;injection GA as <-.
assert(Protected:accounts_state s hp dir(instance_segments ix)(acc_vals empty_rows)).
{ apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
apply(accounts_at_frame s s hp hp dir _ _ _ _ ks ns ord half AT (N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply separated_from_parts;intros b n B c k C;exact(Sep c k b n (or_introl(or_intror C)) B). }
exists hp,ix;refine(conj H(conj GI(conj Width(conj Ready _)))).
pose proof(fresh_instance_is_reusable s hp ix Ready)as(BaseIx & _ & Str & Live).
intros b len Seg;destruct(Span b len Seg)as(L & End).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live BaseIx Str b len Seg)as(B & Wide & Fit).
split;[exact L|split;[exact End|right]].
split;[exact B|split;[exact Wide|split;[left;lia|]]].
intros top Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split;[exact Fit|exists(instance_segments ix),(acc_vals empty_rows);split;[exact Protected|]].
exists b,len;exact(conj Seg(conj(N.le_refl _)(N.le_refl _))).
Qed.
End Qz17fb.

Module Qz17fc.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz159 Qz17fb Qzc08 Qz107e Qz10e4 Qzed2 Qz4f.

Open Scope N_scope.
Definition named_storage_index_span {F}(s:state 64 F) (dir buf:word 64):=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->w2n dir<=w2n b /\ w2n b+len<=w2n buf.

Lemma named_storage_index_span_from_instance {F}(s:state 64 F) dir buf hp ix:
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->(forall b len,instance_segments ix b len ->w2n dir<=w2n b /\ w2n b+len<=w2n buf) ->
named_storage_index_span s dir buf.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(reusable_address_unique s hp h ix q (fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.

Lemma first_beacon_storage_index_span {F}(s:state 64 F)dir buf packet:
initial_physical_storage_index s dir buf packet ->named_storage_index_span s dir buf.
Proof.
intros(h & ix & H & Name & Width & Ready & Places);apply(named_storage_index_span_from_instance s dir buf h ix Name Ready).
intros b n Seg;destruct(Places b n Seg)as(L & End & _);auto.
Qed.
End Qz17fc.

Module Qz17fd.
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

Import Qze99 Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz1709 Qz6f5 Qz16ac Qz16af Qz189 Qze96 Qz116d Qzc0c Qz1147 Qz15b6 Qz15b5 Qz15b3.
Import Qz170a Qz15bc Qz15be.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:=
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_reads_before s hp dir parts records zones(w2n fence) /\
forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Theorem register_scan_from_warm_order {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX) A K.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(more:=protect_early_region parts fence (w2n hp-w2n fence)).
destruct(protect_catalog_later_region s hp dir parts records zones fence (w2n hp-w2n fence) Dir (proj1 Reads) Zones ltac:(lia) ltac:(lia) ltac:(lia))as(D & Slab).
assert(Ret:forall p len,catalog_protected_region parts records zones p len ->catalog_protected_region more records zones p len).
{ intros p len R;exact(retain_catalog_region _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(warm_catalog_from_later_region s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qz17fd.

Module Qz17fe.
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

Import Qze99 Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz1709 Qz6f5 Qz16ac Qz16af Qze96 Qz116d Qzc0c Qz1147 Qz15b6 Qz15b5 Qz15b3.
Import Qz17fd Qz66f Qz189 Qz5ae Qz1102 Qz1140 Qz1146 Qz111f Qz1394.
Lemma empty_directory_from_count {F}(s:state 64 F)hp dir parts records zones:
catalog_directory s hp dir parts records zones ->gas_cell s dir 24=Word(n2w 0) ->
catalog_directory s hp dir parts (fun _=>False)(fun _ _ _ _=>False).
Proof.
intros(H & Name & Low & Bounds & Index & Lists) Count.
split;[exact H|split;[exact Name|split;[exact Low|split;[exact Bounds|split]]]].
- destruct Index as[Empty|((keys & nodes & ord & half & pos & next & Apart & Ready & Nx & Twice & _) & _)].
+ now left.
+ pose proof(proj1(proj1 Ready))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(gas_cell s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as <-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- constructor;intros;contradiction.
Qed.

Theorem zero_count_bounded_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence packet bytes:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
w2n fence<=w2n packet ->gas_cell s dir 24=Word(n2w 0) ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads) Gap Count.
pose (none:=fun _:word 64=>False);pose (empty:=fun (_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall q len,catalog_protected_region parts records zones q len ->catalog_protected_region parts none empty q len).
{ intros q len (Cover & _);split;[exact Cover|split;intros;contradiction]. }
exists hp,parts,none,empty,old,fresh,index;do 18(split;[shelve|]).
{ intros p len S;left;pose proof(proj2 Reads index Name Ready p len S);lia. }
Unshelve. all:try assumption.
- exact(empty_directory_from_count s hp dir parts records zones Dir Count).
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[|exact(proj2 Reads)]|intros;contradiction].
intros p len [Q|[(R & _)|(ad & k & A & _)]];[exact(proj1 Reads p len(or_introl Q))|contradiction|contradiction].
Qed.

Theorem empty_directory_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->gas_cell s dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap Catalog Count.
exact(register_scan_from_warm_order s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables Own Gap
(zero_count_bounded_scan s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qz17fe.

Module Qz17ff.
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
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15ba Qzc08 Qzc09 Qzc06.
Definition catalog_instance {F}(s:state 64 F) hp parts records zones ix :=
instance_ready s hp ix /\ forall b len,instance_segments ix b len -> catalog_protected_region parts records zones b len.
Theorem vector_preserves_catalog_instance {F}(start en b u z:state 64 F)hp dir parts records zones f (vs:list(panSem.v 64)) cmd ls rt rv ix:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->catalog_directory u hp dir parts records zones ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists base len,parts base len /\contained_word base len a) ->
catalog_instance u hp parts records zones ix ->
exists top more rs zs,w2n hp<=w2n top<=w2n heap_limit /\directory_growth hp parts records zones more rs zs /\
catalog_directory z top dir more rs zs /\ catalog_instance z top more rs zs ix.
Proof.
intros M Base Root Target Look Build At Run Dir Al Bound Operand (Ready & Protect).
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv
M Base Root Target Look Build At Run Dir Al Bound Operand)as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact Grow|split;[exact Step|split;[exact End|split]]].
- destruct Ready as(Low & Width & Stride & Contents);split;[exact Low|split;[exact Width|split;[exact Stride|]]].
apply(table_contents_frame u z hp top _ _ _ (table_lanes ix) _ Contents (proj1 Grow) Width eq_refl
(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros p n a Seg Cell;exact(Keep p n a (Protect p n Seg) Cell).
- intros p n Seg;apply(catalog_protected_region_after_growth hp parts records zones more rs zs p n (Protect p n Seg)
(proj2(instance_span u hp ix p n Ready Seg)) Step).
Qed.
End Qz17ff.
