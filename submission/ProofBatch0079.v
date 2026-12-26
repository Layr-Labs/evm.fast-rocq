From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0009 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0045 ProofBatch0047 ProofBatch0013 ProofBatch0012 ProofBatch0060 ProofBatch0022 ProofBatch0066 ProofBatch0030 ProofBatch0059 ProofBatch0067 ProofBatch0042 ProofBatch0043 ProofBatch0015 ProofBatch0018 ProofBatch0068 ProofBatch0069 ProofBatch0023 ProofBatch0029 ProofBatch0051 ProofBatch0037 ProofBatch0025 ProofBatch0078 ProofBatch0071 ProofBatch0055 ProofBatch0026 ProofBatch0034 ProofBatch0007 ProofBatch0028 ProofBatch0033 ProofBatch0046 ProofBatch0073 ProofBatch0057 ProofBatch0044 ProofBatch0053 ProofBatch0054 ProofBatch0076 ProofBatch0070 ProofBatch0021 ProofBatch0001 ProofBatch0077 ProofBatch0072 ProofBatch0049 ProofBatch0038 ProofBatch0036 ProofBatch0024 ProofBatch0035 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0063 ProofBatch0064 ProofBatch0041 ProofBatch0061 ProofBatch0065 ProofBatch0056 ProofBatch0008 ProofBatch0010 ProofBatch0003 ProofBatch0031 ProofBatch0011 ProofBatch0032 ProofBatch0019 ProofBatch0027 ProofBatch0074 ProofBatch0020 ProofBatch0062 ProofBatch0048 ProofBatch0075 ProofBatch0058.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require combin.

Module Qz1a00.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qz3b0.
Import Qz154c Qz82b Qz827 Qz829 Qza0 Qz14ce.
Import Qz19fd.
Import Qz19fe Qz19ec Qz19ff Qz19f9 Qz19e8 Qz1666 Qz1665.
Import Qz1661 Qz160e Qza12 Qz13f0 Qz3c6 Qz154d.
Import Qz19fa Qz1662 Qz81b Qz82c.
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
End Qz1a00.

Module Qz1a01.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qz3b0.
Import Qz154c Qz82b Qz827 Qz829 Qza0 Qz14ce.
Import Qz19fd.
Import Qz19fe Qz19ec Qz19ff Qz19f9 Qz19e8 Qz1666 Qz1665.
Import Qz1661 Qz160e Qza12 Qz13f0 Qz3c6 Qz154d.
Import Qz1a00 Qz14eb Qz143e Qz14fd Qz14fc Qze32.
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
pose proof(Qz143e.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold contained_word in Cell;lia.
+ intros p size Zone;pose proof(account_table_apart_catalog_zone s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qz1a01.

Module Qz1a02.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qza8 Qz3b0.
Import Qz14db Qz14e5 Qz13f0.
Import Qz14d7 Qz14f3 Qz14c5.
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
End Qz1a02.

Module Qz1a03.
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
Import Qz160c Qz1661 Qz1665 Qzb Qz1603 Qz1e Qz2ef Qz34d Qza0 Qzf Qzd Qz1d0 Qz1dd Qz1e3 Qz80b Qz819 Qz9b Qz1a0 Qz459.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz154a Qz14f9 Qz143d Qz14eb Qz14d4 Qz13fc Qz15 Qzc41.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.Qz160c.loc "ad";Const(n2w 0)]))write_lookup).
Import Qza12 Qz12c Qz19e4 Qz19e3.
Import Qz19ef Qz19f0 Qz19e8.
Import Qz19f9.
Import Qz19ed.
Theorem ensure_account_storage_ownership {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial (function_body guestFn_bal_ensure_account) s ->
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
End Qz1a03.

Module Qz1a04.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143e Qz14bc Qz143d Qz14bd Qz15 Qz80b Qz819.
Import Qz2ef Qz14be Qz14bf.
Import Qz14ca Qz14cc Qz1445 Qz14cd Qz14ce Qz1c.
Import Qz14d4 Qz14ea Qz14d5 Qz14f7.
Import Qz14f8.
Import Qz154a Qz14f9 Qzc41 Qz1d5 Qz197.
Import Qz14eb.
Lemma bound_account_scalar {F}(s t mid:state 64 F) q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qz1a03 Qz19f9 Qz1661 Qz160e Qz1665 Qza12.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start root s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached Qz15.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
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
End Qz1a04.

Module Qz1a05.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzed Qz382 Qz432 Qz383.
Import Qz7f5 Qz14c5 Qz1444.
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
End Qz1a05.

Module Qz1a06.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz154b Qz2ef Qz80b Qz1d5 Qz3b0 Qz2c0 Qzc41.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import Qz14eb.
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
Import Qz1a01 Qz1a02 Qz1a04 Qz1a05 Qz19f9 Qz1661 Qz7f5.
Theorem storage_account_row_function {F}kind k(start s t:state 64 F) hp tab segments records zones key idx rv X out:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body(row_function kind))s ->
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
End Qz1a06.

Module Qz1a07.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz154b Qz2ef Qz80b Qz1d5 Qz3b0 Qz2c0 Qzc41.
Import Qz197 Qz1444 Qz1d1.
Import Qz14eb.
Import Qz1a01 Qz1a02 Qz1a04 Qz1a05 Qz19f9 Qz1661 Qz7f5.
Theorem storage_nonce_function {F}(start s t:state 64 F) hp tab segments records zones key idx val rv X out:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(function_body guestFn_add_nonce_change)s ->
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
End Qz1a07.

Module Qz1a08.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qz3b0.
Import Qz154c Qz82b Qz827 Qz829 Qza0 Qz14ce.
Import Qz19fd.
Import Qz19fe Qz19ec Qz19ff Qz19f9 Qz19e8 Qz1666 Qz1665.
Import Qz1661 Qz160e Qza12 Qz13f0 Qz3c6 Qz154d.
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
End Qz1a08.

Module Qz1a09.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a.
Import Qz154b Qz2ef Qz80b Qz1d5 Qz2c0 Qzc41.
Import Qz14f9 Qz1539 Qz1538 Qz513 Qz136 Qz822 Qzc7 Qz1e3 Qz336 Qz3b0.
Import Qz154c Qz82b Qz827 Qz829 Qza0 Qz14ce.
Import Qz19fd.
Import Qz19fe Qz19ec Qz19ff Qz19f9 Qz19e8 Qz1666 Qz1665.
Import Qz1661 Qz160e Qza12 Qz13f0 Qz3c6 Qz154d.
Import Qz1a08 Qz1a00.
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
End Qz1a09.

Module Qz1a0a.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Import Qz13f3 Qz1002.
Import Qz142f Qz10c5 Qz7d6.
Import Qz1430 Qz9c Qzc4 Qz12c.
Import Qz1000 Qz1431 Qz1d0 Qz822 Qza0.
Import alignment.
Import Parameters.
Import Qz7da Qz848 Qz847 Qz81f Qz1bd Qz19d Qz96.
Import Qz1432 Qz7ce.
Import Qz1433 Qz1436 Qz1437.

Import Qz1438 Qz82b.
Import Qz83c Qz143c Qz1439 Qz1e3 Qz143a Qz13fa Qz257.
Local Opaque guestAst.
Import Qz143d Qz1436 Qz1431 Qz819.
Import Qz143e Qz143b.
Import Qz83a Qz143f Qz1444.
Import Qz1445 Qz1446.
Import Qz1447 Qz14d3.
Import Qz14d4.
Import Qz14d5 Qz14b3.
Import Qz14d6 Qz14c5 Qz14d7.
Import Qz14d8 Qz14da Qz14d9 Qz14e1.
Import Qz14e6 Qz14e9 Qz14ed Qz14f4 Qz143c Qz13fa Qz257.
Import Qz14f5 Qz14ca Qz14cf Qz143a Qz14ce.
Import Qz14f9 Qz154b Qz2ef Qz80b Qz1d5 Qz3b0 Qz2c0 Qzc41.
Import Qz154d Qz154e Qz154f Qz14eb Qz1551 Qz1dd Qz7b0 Qz14a6 Qz1543.
Import Qz1a06 Qz1a07 Qz1a09 Qz19f9 Qz1661.
Theorem storage_vector_function {F}(start before s t:state 64 F) cmd hp tab segments records zones rv X out:
List.In cmd vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call before ->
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
End Qz1a0a.

Module Qz1a0b.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qz156a Qz89e Qzc45 Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qz848 Qzd7b Qzdff Qzf20 Qz176c.
Theorem account_vector_retains_transaction_row {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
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
End Qz1a0b.

Module Qz1a0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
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
End Qz1a0c.

Module Qz1a0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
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
End Qz1a0d.

Module Qz1a0e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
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
End Qz1a0e.

Module Qz1a0f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1607 Qz1661 Qz1665 Qz1666 Qz160e Qz1603 Qz166b Qz166d Qz1a0 Qz81e Qz81b Qz9b Qz819 Qz3c6 Qza12 Qz1446 Qz19e8 Qz19f9 Qz12c Qzb.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19ff Qz1680 Qz14fd Qz14fe Qz14d4 Qzd81 Qz1e Qz19fc Qz1773 Qz19cd.
Definition storage_index_private_reads {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=
index_owns rows R(fun _ _=>False)dir ks ns ord half b len \/directory_read_piece s hp dir parts records zones b len.
End Qz1a0f.

Module Qz1a10.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1607 Qz1661 Qz1665 Qz1666 Qz160e Qz1603 Qz166b Qz166d Qz1a0 Qz81e Qz81b Qz9b Qz819 Qz3c6 Qza12 Qz1446 Qz19e8 Qz19f9 Qz12c Qzb.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19ff Qz1680 Qz14fd Qz14fe Qz14d4 Qzd81 Qz1e Qz19fc Qz1773 Qz19cd.
Import Qz1a0f Qz19ec Qze32.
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
pose proof(Qz143e.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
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
End Qz1a10.

Module Qz1a11.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1607 Qz1661 Qz1665 Qz1666 Qz160e Qz1603 Qz166b Qz166d Qz1a0 Qz81e Qz81b Qz9b Qz819 Qz3c6 Qza12 Qz1446 Qz19e8 Qz19f9 Qz12c Qzb.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19ff Qz1680 Qz14fd Qz14fe Qz14d4 Qzd81 Qz1e Qz19fc Qz1773 Qz19cd.
Import Qz1a0f Qz19ec Qze32.
Import Qz1509 Qz19e7.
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
End Qz1a11.

Module Qz1a12.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1607 Qz1661 Qz1665 Qz1666 Qz160e Qz1603 Qz166b Qz166d Qz1a0 Qz81e Qz81b Qz9b Qz819 Qz3c6 Qza12 Qz1446 Qz19e8 Qz19f9 Qz12c Qzb.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19ff Qz1680 Qz14fd Qz14fe Qz14d4 Qzd81 Qz1e Qz19fc Qz1773 Qz19cd.
Import Qz1a0f Qz19ec Qze32.
Import Qz1a10.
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
End Qz1a12.

Module Qz1a13.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz199a Qzf0f Qz145a Qz1502 Qza0c.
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
End Qz1a13.

Module Qz1a14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a11 Qz1a0f Qz19cd Qz19f9 Qz1666 Qz1665 Qz1661 Qz1509.
Import Qz1a12.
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
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qze0e.active_key_region) S)as Ap.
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
End Qz1a14.

Module Qz1a15.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a11 Qz1a0f Qz19cd Qz19f9 Qz1666 Qz1665 Qz1661 Qz1509.
Import Qz1a12.
Import Qz1c0 Qz1a13 Qzf0f Qz152a Qza0c Qz145a Qz1a14.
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
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qze0e.active_key_region) S)as Ap.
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
{ intros a (j & J & ->);change(table_bytes r=52)in W;rewrite W in J;exists key,64;split;[apply Qze0e.active_key_region|].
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
End Qz1a15.

Module Qz1a16.
Import Base Classical.
Import words.
Import panSem.
Import Qz1683 Qz1773 Qz19cd Qz19f9 Qz1a0 Qz3c6 Qz819 Qz18ca Qzd81 Qzdff Qza0f Qza0c Qza12 Qzf0f.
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
End Qz1a16.

Module Qz1a17.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import Qz1683 Qz1681 Qz1682 Qz1a16 Qz19f9 Qz19cd Qz1773 Qz14d4 Qz1509 Qz19e8 Qz3c6 Qz819 Qz1662 Qz19ec Qz19e7 Qz1666 Qz1607 Qz143d Qz1a0 Qz160e Qza12 Qz847 Qz1445 Qz9b Qz1661 Qz1669.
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
End Qz1a17.

Module Qz1a18.
Import Base Classical.
Import words.
Import panSem.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19cd Qz19f9 Qz14d4 Qzd81 Qzdff Qz848 Qzf20 Qz847 Qz89e Qzc45 Qzd7b Qzf0f Qz1a0 Qz3c6 Qz819 Qza0f Qza0c Qza12 Qz1bd Qz19a Qz12c Qzb Qz9b Qz143d Qz1445 Qz19e7.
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
Import Qz84d Qzd78 Qz13fc Qz145a.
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
End Qz1a18.

Module Qz1a19.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qz156a Qz89e Qzc45 Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qz848 Qzd7b Qzdff Qzf20 Qz176c.
Import Qzd8d Qza0f Qzf12 Qz1a0b Qza01.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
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
Import Qz1a15 Qz1a14 Qz1a18 Qze0e Qzd7d Qze13.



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
End Qz1a19.

Module Qz1a1a.
Import Base Classical.
Import words.
Import panSem.
Import Qzd80 Qz84d Qzd78 Qz89e Qzc45 Qzd81 Qz1569.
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
End Qz1a1a.

Module Qz1a1b.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz257 Qz176f.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz257.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz257.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1a1a.
Theorem registered_allocation_runtime_with_words {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial allocation s ->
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
End Qz1a1b.

Module Qz1a1c.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz257 Qz176f.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz257.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz257.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1a1b.
Theorem registered_allocation_runtime {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial allocation s ->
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
End Qz1a1c.

Module Qz1a1d.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz257 Qz176f.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz14ba Qz14d4 Qz14fe Qz1770 Qz1532 Qz1530 Qz1a1c Qz152a Qz1507 Qz14fd Qz176d Qzd8d Qz143e Qz14eb Qza0f Qz1509 Qz176e Qz1523.
Theorem registered_account_index_allocation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial allocation s ->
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
End Qz1a1d.

Module Qz1a1e.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Theorem registered_index_allocation_fields {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz15.entry_call initial(index_record_alloc false)s ->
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
End Qz1a1e.

Module Qz1a1f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1607 Qz1661 Qz1665 Qz1666 Qz160e Qz1603 Qz166b Qz166d Qz1a0 Qz81e Qz81b Qz9b Qz819 Qz3c6 Qza12 Qz1446 Qz19e8 Qz19f9 Qz12c Qzb.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import Qz19ff Qz1680 Qz14fd Qz14fe Qz14d4 Qzd81 Qz1e Qz19fc Qz1773 Qz19cd.
Import Qz1a0f Qz19ec Qze32.
Import Qz1509 Qz19e7.
Import Qz1a10 Qz14ff.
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
End Qz1a1f.

Module Qz1a20.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz9a8 Qz850 Qz1774 Qz152c Qze0e Qz1501.
Import Qz13f7 Qzd78 Qzd79 ProtectedGlobal Qzc0.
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
End Qz1a20.

Module Qz1a21.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz257 Qz176f.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18cd Qz18cc Qzd8d.
Import Qz1a20 Qz13f7 ProtectedGlobal Qz18e5.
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
End Qz1a21.

Module Qz1a22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qzf0f Qz84d Qzd78 Qzd7b Qz848.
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
End Qz1a22.

Module Qz1a23.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qz84d Qzd78 Qzd7b Qz848.
Import Qz1a22 Qzf0f Qz145a.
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
End Qz1a23.

Module Qz1a24.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qz156a Qz89e Qzc45 Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qz848 Qzd7b Qzdff Qzf20 Qz176c.
Import Qz1a23 Qz1a22 Qzd74.
Import ListNotations.
Theorem account_vector_retains_index_coverage {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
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
End Qz1a24.

Module Qz1a25.
Import Qzd80.
Import Qz1569.
Import Base Classical.
Import words.
Import panSem.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19cd Qz19f9 Qz14d4 Qzd81 Qzdff Qz848 Qzf20 Qz847 Qz89e Qzc45 Qzd7b Qzf0f Qz1a0 Qz3c6 Qz819 Qza0f Qza0c Qza12 Qz1bd Qz19a Qz12c Qzb Qz9b Qz143d Qz1445 Qz19e7.
Open Scope N_scope.

Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qz145a Qzd78 Qz197e Qz1210.
Import Qz176f Qzd75 Qz84b Qz84d Qz849.
Import Qzc4 Qz1a23 Qz96 Qzc42.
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
End Qz1a25.

Module Qz1a26.
Import Qz84b.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a20 Qz13f7 Qz1a21 Qz1774 ProtectedGlobal Qzd80 Qzdff Qz84d Qzd78 Qzd7b Qz848.
Import Qz1a22 Qzf0f Qz145a.
Import Qz1a23 Qz795.
Import Qz1a25 Qz197e Qz1a19 Qz1210.
Import Qz9a9 Qz18c1.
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
End Qz1a26.

Module Qz1a27.
Import Qz1569.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qz156a Qz89e Qzc45 Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qz848 Qzd7b Qzdff Qzf20 Qz176c.
Import Qz197f Qz197e Qz1771 Qz1210.
Import ListNotations.
Theorem account_vector_retains_lookup_coverage {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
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
End Qz1a27.

Module Qz1a28.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Definition account_scan_workspace {F}(s:state 64 F)(bs tx buf arr msg:word 64) owns X :=
protected_account_read_mark s bs tx X /\ X buf 64 /\ X (n2w 88)(w2n arr+128-88) /\ account_index_tables_covered s bs X /\ covers_runtime_lookup s bs tx msg owns X.
Lemma account_workspace_frame {F}(s t:state 64 F)bs tx buf arr msg owns X:
state_frame t=state_frame s ->account_scan_workspace s bs tx buf arr msg owns X ->account_scan_workspace t bs tx buf arr msg owns X.
Proof. intros E (Mk & Buf & P & C & Look);exact(conj(protected_account_read_mark_frame s t bs tx X E Mk)(conj Buf(conj P(conj(account_index_covered_frame s t bs X E C)(lookup_coverage_same_frame s t bs tx msg owns X E Look))))). Qed.
End Qz1a28.

Module Qz1a29.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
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
End Qz1a29.

Module Qz1a2a.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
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
End Qz1a2a.

Module Qz1a2b.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qzdff Qzd7b Qz1530 Qz13fb Qz15 Qz176a Qz96 Qza0 Qz2ef.
Import Qz1210 Qz1569 Qz18cb Qz257 Qz176f.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18cd Qz18cc Qzd8d.
Import Qz18e3 Qz1902 Qz18c3 Qzf12.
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
End Qz1a2b.

Module Qz1a2c.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a2b Qz18cb Qz19cc.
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
End Qz1a2c.

Module Qz1a2d.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18cb Qz18e5.
Import Qz176a Qzdff Qzf0f Qz848 Qzb Qz12c Qz96 Qz847 Qzd7b.
Theorem account_witness_scan_fields input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz1a2d.

Module Qz1a2e.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz19d1 Qz176a.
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
End Qz1a2e.

Module Qz1a2f.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz13fc Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18e8 Qz1a10 Qz19cd Qz19f9 Qz1666 Qz14d4 Qz1a1f Qz14ff Qz1a11 Qz1a0f Qz1661 Qz1665.
Theorem account_witness_registered_storage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) out prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz1a2f.

Module Qz1a30.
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
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Local Abbreviation setter := (function_body guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key union_member)(functions guestAst) &&
keeps_key key union_member setter)[strlit "bs";strlit "ts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1a15.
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
End Qz1a30.

Module Qz1a31.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a30 Qz18c3 Qz1903 Qz84d Qz15e4 Qzf12.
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
End Qz1a31.

Module Qz1a32.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a30 Qz1903 Qz84d Qz15e4 Qzf12.
Import Qz1a31 Qz9a9.
Import Qzf0f Qz1457 Qz18c3 Qz14ba.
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
End Qz1a32.

Module Qz1a33.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18e8 Qz1a10 Qz19cd Qz19f9 Qz1666 Qz14d4 Qz1a1f Qz14ff Qz1a11 Qz1a0f Qz1661 Qz1665.
Import Qzf0f Qzdff Qz145a Qzc42 Qz13fc.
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
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz1a33.

Module Qz1a34.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18e8 Qz1a10 Qz19cd Qz19f9 Qz1666 Qz14d4 Qz1a1f Qz14ff Qz1a11 Qz1a0f Qz1661 Qz1665.
Import Qzf0f Qzdff Qz145a Qzc42 Qz13fc.
Import Qz1a33 Qzd7b Qz848 Qzf20 Qz84d.
Theorem account_witness_keeps_block_index input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz1a34.

Module Qz1a35.
Import Qzd80.
Import Qz1569.
Import Base Classical.
Import words.
Import panSem.
Import Qz1a17 Qz1a16 Qz1683 Qz1773 Qz19cd Qz19f9 Qz14d4 Qzd81 Qzdff Qz848 Qzf20 Qz847 Qz89e Qzc45 Qzd7b Qzf0f Qz1a0 Qz3c6 Qz819 Qza0f Qza0c Qza12 Qz1bd Qz19a Qz12c Qzb Qz9b Qz143d Qz1445 Qz19e7.
Open Scope N_scope.

Import Qz1a18 Qz1770 Qz1564 Qz1507 Qz1509 Qz145a Qzd78 Qz197e Qz1210.
Import Qz176f Qzd75 Qz84b Qz84d Qz849.
Import Qz197f.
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
End Qz1a35.

Module Qz1a36.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18e8 Qz1a10 Qz19cd Qz19f9 Qz1666 Qz14d4 Qz1a1f Qz14ff Qz1a11 Qz1a0f Qz1661 Qz1665.
Import Qzf0f Qzdff Qz145a Qzc42 Qz13fc.
Import Qz1a33 Qzd7b Qz848 Qzf20 Qz84d.
Import Qz1a35 Qz197e Qz1a20 Qz13f7 Qzc0.
Theorem account_witness_keeps_lookup_coverage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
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
End Qz1a36.

Module Qz1a37.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz18cb Qz19cc Qz1a2c Qz1a29 Qz18e6 Qz18c1 Qzd0f.
Import Qz1a2d Qz1a2e Qz176a.
Import Qz1a2f Qz19f9 Qz19cd Qza12 Qz819 Qz1a0.
Import Qz1a32 Qz1a33 Qz1a34 Qz13fc.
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
Import Qz1a26 Qz1a36 Qz197e.
End Qz1a37.

Module Qz1a38.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1683 Qz1a18 Qz1a16 Qz1a17 Qzd74 Qza12 Qz1662 Qz1665 Qz1666 Qz1681 Qz1682 Qz1680 Qz1445 Qz819 Qza0c Qz145a Qzd81 Qz166b Qz13fc Qzdff Qz1a0 Qz9b.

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
End Qz1a38.

Module Qz1a39.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1a0 Qz1a38 Qza12 Qz13fc Qz145a Qzf0f Qz9b.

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
End Qz1a39.

Module Qz1a3a.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz176f Qz1210.
Import Qzd8d.
Import Qz18c9 Qz769 Qz1770 Qz1773 Qz1c0 Qza0f Qz1509 Qzc45 Qz1505 Qz1768 Qz1767 Qz1765.
Import Qz18ca Qz176e Qz18ba.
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
End Qz1a3a.

Module Qz1a3b.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz176f Qz1210.
Import Qzd8d.
Import Qz18c9 Qz769 Qz1770 Qz1773 Qza0f Qz1509 Qzc45 Qz1505 Qz1768 Qz1767 Qz1765.
Import Qz1a3a Qz818 Qz1c0 Qz5be Qz143d Qz14f5 Qz14fb Qz14d4 Qz1568.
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
End Qz1a3b.

Module Qz1a3c.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176c Qza12 Qzc42 Qza0c.
Definition catalog_instance {F}(s:state 64 F) hp parts records zones ix :=
instance_ready s hp ix /\ forall b len,instance_segments ix b len -> catalog_protected_region parts records zones b len.
Theorem vector_preserves_catalog_instance {F}(start en b u z:state 64 F)hp dir parts records zones f (vs:list(panSem.v 64)) cmd ls rt rv ix:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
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
End Qz1a3c.

Module Qz1a3d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1683 Qz1a18 Qz1a16 Qz1a17 Qzd74 Qza12 Qz1662 Qz1665 Qz1666 Qz1681 Qz1682 Qz1680 Qz1445 Qz819 Qza0c Qz145a Qzd81 Qz166b Qz13fc Qzdff Qz1a0 Qz9b.

Open Scope N_scope.
Import Qz1a3b Qz81f Qz14d4 Qz1509 Qz1a3c Qz19ec Qz19e7 Qz81b Qz12c Qz1a38 Qz14d3 Qzb Qz1446 Qzb0.
Theorem empty_catalog_registers_storage_index {F}(s:state 64 F) prior dir buf hp parts records zones:
slab_joint prior buf dir buf s ->
catalog_directory s hp dir parts records zones ->gas_cell s dir 24=Word(n2w 0) ->
exists ix more,
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\
(forall b len,parts b len ->more b len) /\
catalog_directory s hp dir more (fun _=>False)(fun _ _ _ _=>False) /\
catalog_instance s hp more (fun _=>False)(fun _ _ _ _=>False) ix.
Proof.
intros(top & acc & ks & ns & ord & half & ix & H & A & FH & Hi & PB & GA & Base & AT & AS & GI & Width & Ready & Span & Sep) Dir Count.
destruct(empty_directory_from_count s hp dir parts records zones Dir Count)as(Hp & Name & Low & Bounds & Index & Lists).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
rewrite Name in GA;injection GA as <-.
pose (more:=fun b len=>parts b len \/instance_segments ix b len).
assert(Protected:accounts_state s hp dir(instance_segments ix)(acc_vals empty_rows)).
{ apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
apply(accounts_at_frame s s hp hp dir _ _ _ _ ks ns ord half AT (N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply separated_from_parts;intros b n B c k C;exact(Sep c k b n (or_introl(or_intror C)) B). }
exists ix,more;split;[exact GI|split;[exact Width|split;[intros;now left|split]]].
- split;[exact Hp|split;[exact Name|split;[exact Low|split]]].
+ intros b n [Part|Seg];[exact(Bounds b n Part)|].
destruct(fresh_instance_is_reusable s hp ix Ready)as(B & _ & Str & Live).
exact(reusable_table_contents_segments s hp _ _ _ _ Live B Str b n Seg).
+ split;[|constructor;intros;contradiction].
left;destruct Index as[(k & nd & o & h & Ly & Head & E & Min & Ak & An & Ao & End & Apart)|
((k & nd & o & h & pos & next & Apart & R & Nx & Twice & _) & _)].
* exists k,nd,o,h;split;[exact Ly|split;[exact Head|split;[exact E|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros p n [Part|Seg];[exact(Apart p n Part)|].
apply(separated_from_parts (instance_segments ix) dir k nd o (2*h));[|exact Seg].
intros b len B c m C;apply(account_table_piece_apart s hp dir _ _ parts c m b len Protected);[|exact B].
apply(accounts_at_table_piece s hp dir parts (acc_vals empty_rows) k nd o h c m);[left;auto 12|exact C].
* pose proof(proj1(proj1 R))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(gas_cell s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as <-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- split;[exact Ready|intros b n Seg;split;[exists b,n;split;[now right|split;lia]|split;intros;contradiction]].
Qed.
End Qz1a3d.

Module Qz1a3e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1683 Qz1a18 Qz1a16 Qz1a17 Qzd74 Qza12 Qz1662 Qz1665 Qz1666 Qz1681 Qz1682 Qz1680 Qz1445 Qz819 Qza0c Qz145a Qzd81 Qz166b Qz13fc Qzdff Qz1a0 Qz9b.

Open Scope N_scope.
Import Qz1a3b Qz81f Qz14d4 Qz1509 Qz1a3c Qz19ec Qz19e7 Qz81b Qz12c Qz1a38 Qz14d3 Qzb Qz1446 Qzb0.
Import Qz1a3d Qz19cd Qz1773 Qz1770 Qz14ff.
Import Qz19f9 Qz19e8.
Definition indexed_storage_scan_ownership {F} X (s:state 64 F) dir packet hp parts records zones :=
storage_scan_ownership X s dir packet hp parts records zones /\ exists ix,
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance s hp parts records zones ix.
Theorem registered_scan_storage_index_entry {F}(s:state 64 F) prior bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet) ->
slab_joint prior buf dir buf s ->gas_cell s dir 24=Word(n2w 0) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(indexed_storage_scan_ownership X s dir packet).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & origin & registry & regions & Inv & Ac & Private) & IX) Slab Count.
destruct(empty_catalog_registers_storage_index s prior dir buf hp parts records zones Slab D Count)
as(ix & more & Named & Size & Extend & Dir & Protected).
pose (none:=fun _:word 64=>False);pose (empty:=fun (_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more none empty b len).
{ intros b len ((p & m & P & L & U) & _);split;[exists p,m;auto|split;intros;contradiction]. }
split;[exact T|exists hp,more,none,empty,old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[|exists ix;auto]].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _ (P p len S))].
+ exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;split;[intros ad Bad;contradiction|intros q m (ad & k & Bad & _);contradiction].
Qed.

Lemma forget_registered_storage_index {F}(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & Storage & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat Storage)|exact IX].
Qed.
End Qz1a3e.

Module Qz1a3f.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz156f Qz353 Qz351 Qz2c4 Qz348 Qz4b2 Qzd77 Qzdfe Qzd8c Qzd7d Qzd80 Qz1567 Qz13fc Qz12c Qzb Qza0 Qz2ef Qz96 Qz1e Qz15 Qz1dd Qz1d0.
Open Scope N_scope.


Import Qz18be Qz176e Qz1568 Qzf20 Qz1566 Qz1a0.
Import Qzdff Qz14f9 Qz18ba Qzd81 Qza12 Qz18bf Qz13fc.
Import Qz1773 Qz1770 Qz14eb Qz18c0.
Import Qz19f9 Qz19cd Qz1661 Qz1665.
Import Qzd74 Qz1a3e Qz1a3c.
Lemma indexed_storage_ownership_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X t dir packet).
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & (origin & registry & regions & Before & Accounts & Private) & ix & Named & Width60 & Live & Guard) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
assert(After:indexed_storage_scan_ownership X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(xinv_frame X origin s t hp registry regions packet Frame Before)|split;[change(accounts_inv(state_frame t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(instance_ready(state_frame t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ => split;[|exact After] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz1a3f.

Module Qz1a40.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1a0 Qza12 Qz13fc Qz145a Qzf0f Qza0.
Definition storage_index_origin {F}(s t:state 64 F):=
forall top item,heap_ptr_at t top ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item)) ->instance_ready t top item ->
exists hp,heap_ptr_at s hp /\ FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address item)) /\instance_ready s hp item.
Lemma storage_index_origin_from_row {F}(s t:state 64 F) hp top r:
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) ->instance_ready s hp r ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address r)) ->instance_ready t top r ->
storage_index_origin s t.
Proof.
intros P A B C D h q _ N R;assert(q=r)by(apply(reusable_address_unique t h top q r(fresh_instance_is_reusable t h q R)(fresh_instance_is_reusable t top r D));rewrite C in N;now injection N).
subst q;exists hp;auto.
Qed.
Lemma storage_index_origin_frame {F}(s t:state 64 F):state_frame t=state_frame s ->storage_index_origin s t.
Proof.
intros E hp r H N R;exists hp;split;[change(heap_ptr_at(state_frame t)hp)in H;now rewrite E in H|split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address r)))in N;now rewrite E in N|change(instance_ready(state_frame t)hp r)in R;now rewrite E in R]].
Qed.
Lemma storage_index_origin_trans {F}(s t u:state 64 F):storage_index_origin s t ->storage_index_origin t u ->storage_index_origin s u.
Proof. intros A B h r H N R;destruct(B h r H N R)as(p & P & G & Ready);exact(A p r P G Ready). Qed.
End Qz1a40.

Module Qz1a41.
Import Base.
Import words.
Import panSem.
Import Qz14d4 Qz1666 Qz1662 Qz143d Qz19fb Qz19fa Qz19ec Qz19e7 Qz1446 Qz1445 Qz1a0.
Open Scope N_scope.

Definition union_parts (P Q:word 64->N->Prop) b len:=P b len \/Q b len.

Theorem catalog_union_directory {F}(s:state 64 F)hp dir P Q records extra az bz:
catalog_directory s hp dir P records az ->catalog_directory s hp dir Q extra bz ->
catalog_directory s hp dir (union_parts P Q)(fun p=>records p /\extra p)(common_list_zones az bz).
Proof.
intros D E;pose proof(common_catalog_directory s hp dir P Q records extra az bz D E)as(H & Name & Low & PB & I & Lists).
destruct E as(_ & _ & _ & QB & J & _).
set(vals:=fun p=>records p /\extra p).
pose proof(I:accounts_state s hp dir P (framed_builder_value s P(fun _ p=>vals p)))as AI.
pose proof(J:accounts_state s hp dir Q (framed_builder_value s Q(fun _ p=>extra p)))as AJ.
destruct(accounts_at_intro _ _ _ _ _ AI)as(ks & ns & ord & half & AT).
split;[exact H|split;[exact Name|split;[exact Low|split]]].
- intros b len [B|B];auto.
- split.
+ apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
eapply accounts_at_frame;[exact AT|reflexivity|reflexivity|reflexivity|intros;reflexivity| |].
* apply separated_from_parts;intros b len [B|B] c k S.
-- exact(account_table_piece_apart s hp dir _ _ _ c k b len AI (accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT S) B).
-- exact(account_table_piece_apart s hp dir _ _ _ c k b len AJ (accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT S) B).
* intros v V u Agree;exact(V s (fun _ _ _ _ _=>eq_refl)).
+ destruct Lists as[L R C A Pairs Limit];constructor;try assumption.
* intros ad Known;destruct(R ad Known)as(b & n & B & Lo & Hi);exists b,n;split;[now left|auto].
* intros ad k b n Known Z;destruct(C ad k b n Known Z)as(x & m & B & Lo & Hi);exists x,m;split;[now left|auto].
Qed.
End Qz1a41.

Module Qz1a42.
Import Base Classical.
Import words.
Import panSem.
Import Qz19fb Qz1773 Qz19cd Qz19f9 Qz14d4 Qzd81 Qz1505 Qz14ff Qz1509 Qz1446 Qz1770 Qz1564 Qz1507 Qz19e8 Qz819 Qz176d Qz1a0 Qz12c Qz9b.
Open Scope N_scope.

Import finite_map.
Import Qz1a41 Qz1a3e Qz1a3c Qz13fc Qza12.
Theorem register_independent_storage_index {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X hp privateParts privateRecords privateZones ix:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet) ->
catalog_directory s hp dir privateParts privateRecords privateZones ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->catalog_instance s hp privateParts privateRecords privateZones ix ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet).
Proof.
intros(T & h & parts & records & zones & old & fresh & index & H & Dir & B & Tx & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & origin & registry & R & Before & Accounts & Own) & IX)
Private Named Size (Live & Guard).
pose proof(proj1 Private)as P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
set(rs:=fun p=>records p /\privateRecords p);set(zs:=common_list_zones zones privateZones).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region (union_parts parts privateParts) rs zs b k).
{ intros b k (C & A & Z);split;[destruct C as(q & m & Q & L & U);exists q,m;split;[now left|auto]|split].
- intros p [O _];exact(A p O).
- intros p j q len [O _] [(v & size & Known & Lower & Upper) _];destruct(Z p j v size O Known);unfold segment_apart;lia. }
assert(JoinDir:catalog_directory s h dir (union_parts parts privateParts) rs zs)by exact(catalog_union_directory s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:catalog_address_floor dir rs zs floor).
{ destruct Floor as(Low & FloorRecord & Min);split;[exact Low|split;[intros p [O _];exact(FloorRecord p O)|]].
intros p j b k [O _] [(q & len & Known & L & U) _];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:catalog_warm_rows s h (union_parts parts privateParts) rs zs msg).
{ destruct Heat as(C & warm & W & Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(PeerLive & Tab);split;[exact PeerLive|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:private_storage_apart registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR & PZ);split;[intros p [O _];exact(PR p O)|].
intros b len(p & j & [O _] & (q & size & Z & Low & High) & _).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold segment_apart;lia. }
split;[exact T|exists h,(union_parts parts privateParts),rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|split;[exists origin,registry,R;auto|exists ix]].
split;[exact Named|split;[exact Size|split;[exact Live|]]].
intros b len Seg;destruct(Guard b len Seg)as((p & m & Q & L & U) & RecordApart & ListApart).
split;[exists p,m;split;[now right|auto]|split].
+ intros ad [_ Known];exact(RecordApart ad Known).
+ intros ad k q cap [_ Known] [_ (v & size & Z & StartQ & EndQ)].
destruct(ListApart ad k v size Known Z);unfold segment_apart;lia.
Qed.
End Qz1a42.

Module Qz1a43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144b Qz1455 Qzd7b Qz847 Qz89e Qzc45 Qza12 Qzc42 Qza0c Qz96 Qz819 Qz123c Qz848.
Open Scope N_scope.
Import Parameters.
Import Qzd77.
Import Qzd74 Qzcef Qzd81 Qz13fc Qzd78 Qz1457 Qza0f Qzd8d Qz5bd.
Import Qz1458.
Import Qz1a0 Qz18cd Qz3c6.
Definition builder_indices_apart ac st:=apart_from(instance_segments ac) st.
Lemma builder_indices_apart_sym ac st:builder_indices_apart ac st ->builder_indices_apart st ac.
Proof. intros A b n c k S T;specialize(A c k b n T S);unfold segment_apart in *;tauto. Qed.
Lemma builder_indices_apart_relocate {F}(s t:state 64 F)hp top a b a':
instance_ready s hp b ->instance_ready t top a' ->table_address a'=table_address a ->
(a'=a \/w2n hp<=w2n(array_keys(table_arrays_at a'))) ->
builder_indices_apart a b ->builder_indices_apart a' b.
Proof.
intros R A Addr Rel Before base len p k S P.
destruct(relocated_index_segment t hp top a a' base len A Addr Rel S)as[Old|New];[exact(Before base len p k Old P)|].
destruct(instance_span s hp b p k R P);right;lia.
Qed.
End Qz1a43.

Module Qz1a44.
Import Qz1a40.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a30 Qz18c3 Qz1903 Qz84d Qz15e4 Qzf12.
Import Qz1a31 Qz1a39 Qz1a3e Qz1a42 Qz1a43 Qz769 Qz166c Qz14fe.
Definition named_storage_index_apart {F}(s:state 64 F)dst:=
forall hp ix r,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->instance_ready s hp r ->table_address r=dst ->builder_indices_apart r ix.
Theorem registered_block_insert_indexed_scan {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->table_address r=dst ->forall c k,instance_segments r c k ->X c k) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
named_storage_index_span s dir buf ->named_storage_index_apart s dst ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_index_span t dir buf /\named_storage_index_apart t dst /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(registered_block_insert_storage s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(registered_indexed_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(bound_block_insert_origin s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item0 & Named & Width60 & Ready60 & Guard) & IX).
assert(E:hp=h)by(unfold heap_ptr_at in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(row_binding_member s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(reusable_address_unique s hp hp r item(fresh_instance_is_reusable s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(gas_cell s bs(record_offset br)=Word(table_address item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item0))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item0).
{ destruct Ready60 as(Base & Wi & Wide & Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item0)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(L & Size0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(apart_as_segments(instance_segments item0)r)(builder_indices_apart_sym r item0 Separated) b len Seg). }
split;[|split;[exact(storage_index_origin_from_row s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(named_storage_index_span_from_instance t dir buf top item0 NamedT Ret (Span hp item0 H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L & Size0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(apart_as_segments(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size (-> & ->) Seg;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir (Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg) b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(reusable_address_unique t h top ix' item0(fresh_instance_is_reusable t h ix' ReadyI)(fresh_instance_is_reusable t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(reusable_address_unique t h top r' q(fresh_instance_is_reusable t h r' ReadyR)(fresh_instance_is_reusable t top q New));congruence).
subst ix' r';exact(builder_indices_apart_relocate s t hp top r item0 q Ready60 New (eq_trans IdT(eq_sym Id)) Origin Separated).
- unfold load_table;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & TF & _);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz1a44.

Module Qz1a45.
Import Qz1a40.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18bd Qz1773 Qz18c1 Qz176a Qzf20 Qz1e Qz15 Qz1e3 Qza0 Qz2ef Qzf Qzd Qz1dd Qz1d0 Qz1580 Qz2be Qza01 Qzd1b Qz14a5 Qz7f8 Qz7b2 Qzd6b Qz9f1 Qzc4 Qze13 Qz26.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz1bd Qze12 Qzd77 Qzd80 Qzd81 Qzdff Qz1475 Qz988 Qz987 Qz18c2 Qzf12 Qz819 Qza12 Qz89e Qzc45 Qzc42 Qzf0f Qz1a0 Qz12c Qza0c Qz96 Qz848 Qzb Qzd7d Qze03 Qzd7b Qz847 Qz3c6.
Import lemmas.
Import Qz1a0c Qz1529 Qz1505 Qz850 Qz1774 Qz1501.
Import Qz1901 Qz152c Qze0e Qzd78 Qzd79 Qz80b Qzd7f Qzd77 Qz96 Qz9a8.
Import alignment.
Import Qzf12 Qzd8d Qz7f5 Qz81b Qz13f3 Qz1529.
Import SourceSemantics Parameters.
Import Qz1bd Qz9b Qz1b6 Qz257 Qz143c.
Import Qz1a0d Qz1a0e Qz1a10 Qz1a0f Qz1666 Qz1665 Qz1661 Qz1509.

Import Qz1a15 Qz1530 Qz1a1d Qz1a1e Qz13fb Qz18cb Qzd74 Qz14ba Qz3c6 Qz1a1f Qz143d Qzd77 Qz96 Qz145a Qz14d4 Qz1a11 Qz19e8 Qz13fc Qz1a12 Qz19cd Qz19f9.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1a30 Qz18c3 Qz1903 Qz84d Qz15e4 Qzf12.
Import Qz1a31 Qz9a9.
Import Qz1a44 Qz1a39 Qz1a3e Qz1a3f Qz769.
Lemma named_storage_span_frame {F}(s t:state 64 F)dir buf:
state_frame t=state_frame s ->named_storage_index_span s dir buf ->named_storage_index_span t dir buf.
Proof. intros E Old h r P N R;apply(Old h r);[change(heap_ptr_at(state_frame t)h)in P;now rewrite E in P|change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address r)))in N;now rewrite E in N|change(instance_ready(state_frame t)h r)in R;now rewrite E in R]. Qed.
Lemma named_storage_apart_frame {F}(s t:state 64 F)dst:
state_frame t=state_frame s ->named_storage_index_apart s dst ->named_storage_index_apart t dst.
Proof. intros E Old h ix r P N A B Id;apply(Old h ix r);[change(heap_ptr_at(state_frame t)h)in P;now rewrite E in P|change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in N;now rewrite E in N|change(instance_ready(state_frame t)h ix)in A;now rewrite E in A|change(instance_ready(state_frame t)h r)in B;now rewrite E in B|exact Id]. Qed.
Theorem account_read_mark_indexed_scan {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_index_span s dir buf ->named_storage_index_apart s (load_table(memory s)bs 72) ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
storage_index_origin s t /\named_storage_index_span t dir buf /\named_storage_index_apart t (load_table(memory t)bs 72) /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y,(forall b len,X b len ->Y b len) /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h & os & fs & ws & _ & _ & _ & BL & TL & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) rv (proj1 M) Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->table_address r=table_address q ->forall b len,instance_segments r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in P;now rewrite Entry in P|change(instance_ready(state_frame en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:load_table(memory s)bs 72=table_address q)by(change(theWord(gas_cell s bs(record_offset account_index_table))=table_address q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(registered_block_insert_indexed_scan en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X Me Ie Cov Member InSpec eq_refl D S I T K V (named_storage_span_frame s en dir buf Entry Span)(named_storage_apart_frame s en _ Entry Away) Body)
as(FinalIx & Origin & SpanF & ApartF & ReadF).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(registered_block_insert_storage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final & W & top & row & Hp & R & Id & All).

set(Y:=read_mark_regions en fin X)in *.
assert(Cell:gas_cell fin bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply(W bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:load_table(memory t)bs 72=table_address q).
{ change(load_table(memory(state_frame t))bs 72=table_address q);rewrite Exit;unfold load_table;change(theWord(gas_cell fin bs 72)=table_address q);rewrite Cell;change(theWord(gas_cell en bs(record_offset account_index_table))=table_address q);rewrite D;reflexivity. }
split;[exact(storage_index_origin_trans s en t (storage_index_origin_frame s en Entry)(storage_index_origin_trans en fin t Origin (storage_index_origin_frame fin t Exit)))|].
split;[exact(named_storage_span_frame fin t dir buf Exit SpanF)|split;[rewrite BindT;exact(named_storage_apart_frame fin t _ Exit ApartF)|split]].
- change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(indexed_storage_ownership_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:instance_ready fin hp r)by(change(instance_ready(state_frame t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:gas_cell fin bs 72=Word(table_address r))by(change(gas_cell(state_frame t)bs 72=Word(table_address r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(reusable_address_unique fin hp top r row(fresh_instance_is_reusable fin hp r Rf)(fresh_instance_is_reusable fin top row R));change(gas_cell en bs 72=Word(table_address q))in D;congruence).
subst r;exact All.
Qed.
End Qz1a45.

Module Qz1a46.
Import Qz1a40.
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
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qz14bb Qz145a Qz1457.
Import Qz1532 Qz155a.
Import Qz18e2 Qz1773 Qzf20 Qzd80 Qzd81 Qzd77 Qzd7d Qz155b Qz1559 Qz1770.
Import Qz18e8 Qz1a10 Qz19cd Qz19f9 Qz1666 Qz14d4 Qz1a1f Qz14ff Qz1a11 Qz1a0f Qz1661 Qz1665.
Import Qz1a2f Qz1a39 Qz1a42 Qz1a3e Qz769 Qz166c Qz13fc Qz14fe Qza0c.
Theorem account_witness_indexed_scan input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
named_storage_index_span en dir buf ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X last dir packet) /\ storage_index_origin en last /\ named_storage_index_span last dir buf /\load_table(memory last)tx 40=load_table(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(account_witness_registered_storage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv (proj1 Me) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold heap_ptr_at in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key) _ _ Run)as Gl.
assert(Lower:catalog_address_floor dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(witness_word_kept en last a rv (proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in *;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base & W & Wide & Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame en last hp next _ _ _ (table_lanes item)_ Live (proj1 Grow) W eq_refl Dom Byte).
intros b len a Seg C;pose proof(Slab b len Seg);pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD & _);apply Keep;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(register_independent_storage_index last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame en last hp next dir parts parts records zones Dir Me Dom Byte Hn (proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:storage_index_private_reads en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_ & _ & End).
apply Keep;unfold contained_word in C;lia.
- exact(named_storage_index_span_from_instance last dir buf next item NamedT Ret (Span hp item H Named Ready60)).
- unfold load_table;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h & os0 & fs0 & ws0 & Ptr & A & Lim & BT & TF & FM & MF & FP & _);
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1a46.

Module Qz1a47.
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
Import Qzd73 Qzd78 Qzcef Qzd60 Qz9b Qz1a0.
Theorem initialized_first_slab_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b first bs pl rows n bo arr lo buf hp,reached Qz15.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame b /\
(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
sourceBase<=w2n bs /\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\prepared_block_tables first bs pl rows n bo arr /\
w2n sponge_frontier<=w2n bs /\w2n(block_key_address bs)+64<=w2n arr+128 /\
initialized_builder_tables first lo buf builder_rows /\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
88<=w2n lo /\sourceBase<=w2n lo /\heap_ptr_at first hp /\w2n buf+64<=w2n hp<=w2n heap_limit.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)as M.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & At & First & Same & Which & J & W & Key & Hb & Block & Builders).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Same W Block Key Hb
(initialized_system_key_address input ctxt s0 k first _ first D Root(reached_root _ _)) J Builders)as Prepared.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & wslo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b0(proj1 M)At Site)as <-.
destruct Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _);destruct W as(_ & B & _ & _ & Rlo & Rend & _).
rewrite B in Base;injection Base as <-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo & buf & hp & Earlier & Ptr & Al & Size & Buf & Built).
destruct J as(h & key & log & rec & tab & _ & _ & _ & _ & _ & _ & _ & Sep & _).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End Qz1a47.

Module Qz1a48.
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
Import Qzd73 Qzd78 Qzcef Qzd60 Qz9b Qz1a0.
Import Qz7b0 Qz168a Qz1688 Qz1685 Qz7b1 Qz1a47.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz168e Qz7d2 Qz350.
Definition system_message_requirements {F}(start first:state 64 F)lower lo buf:=
slab_callee_ok sys_body first first lo buf(strlit "process_message_call") \/
(exists previous,lower=previous+1 /\msg_slab_sites start first lower lo buf).
Theorem first_system_incorporation_slab input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sys_body sys ->lower<=clock sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
exists b first lo buf,reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b sys_body first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
initialized_builder_tables first lo buf builder_rows /\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
sourceBase<=w2n lo /\(exists hp,heap_ptr_at first hp /\w2n buf+64<=w2n hp<=w2n heap_limit) /\
forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
system_message_requirements start first lower lo buf ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\setup_inv first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(initialized_first_slab_layout input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & bs & pl & rows & n & bo & arr & lo & buf & hp & At & First & Same & Which & Low & Bs & Prepared & Front & Key & Builder & Buf & Lo & BaseLo & H & Size).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Init:setup_inv first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run [Msg|(prev & -> & Sites)].
- exact(system_slab_arena input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(system_slab_sites input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End Qz1a48.

Module Qz1a49.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz7b5 Qz34b Qz348 Qzb0 Qz5ec Qz9b Qz339.
Import alignment.

Import Qz7b0 Qz5d8 Qzc8c Qz633 Qz5d6 Qz5d5 Qz5d4 Qz5d7 Qz306 Qz382 Qz432.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition before_incorporation(p:prog 64):=match p with
|Seq(panLang.Call(Some(None,None))f []) _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Lemma incorporation_frame_checks:
forallb(excluded_entry before_incorporation arena_family)(functions guestAst)=true /\
forallb(excluded_entry before_incorporation init_only)(functions guestAst)=true /\
forallb(excluded_entry before_incorporation writer_family)(functions guestAst)=true /\
check_marks [] sys_body=true /\writes_other_heap sys_body=true /\excludes_site mem_init_mark after_memory_init sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma incorporation_site_marked:before_incorporation system_incorporate_then_mark=true.
Proof. rewrite system_incorporate_shape;reflexivity. Qed.
Theorem incorporation_entry_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start system_incorporate_then_mark s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Time;destruct incorporation_frame_checks as(W & I & _).
refine(paired_source_arena before_incorporation start s _ lower W I eq_refl eq_refl _ _ _ M B U P incorporation_site_marked At Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem incorporation_heap_frontier {F}(first before:state 64 F)low:
code first=guest_table ->allocated_through low(globals first) ->reached sys_body first system_incorporate_then_mark before ->
allocated_through low(globals before).
Proof.
intros C Init At;destruct incorporation_frame_checks as(_ & _ & Table & Marks & Pure & No).
assert(NoInit:forall q y args,reached sys_body first q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from sys_body first low 0).
{ apply(all_saved_floors sys_body first low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property sys_body first lower (above_floor low) C (reachable_floor_writer sys_body first low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(reached_pointer_property sys_body first 0 (above_floor low) C (reachable_floor_writer sys_body first low C NoInit 0 Saved)
before_incorporation Table Init Pure _ _ At incorporation_site_marked(N.le_0_l _)).
Qed.
End Qz1a49.

Module Qz1a4a.
Import panLang.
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
Import Qzd73 Qzd78 Qzcef Qzd60 Qz9b Qz1a0.
Import Qz7b0 Qz168a Qz1688 Qz1685 Qz7b1 Qz1a47.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1a48 Qz1a49 Qz1683 Qz1684 Qz9ab Qza14 Qz7b0 Qzaf Qz432 Qzd74.
Import Qz14c0 Qz1c0 Qz1bd Qz96.
Import Qzf0f Qz1953 Qz1a43 Qza0c Qz145a Qza12 Qz13fc Qz819.
Definition named_builder_indices_apart {F}(s:state 64 F):=forall hp ac st,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ac)) ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp ac ->instance_ready s hp st ->builder_indices_apart ac st.
Example system_account_index_name:
forallb(Qz257.entry_ok(builder_index_name false)Qz13fa.after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)Qz13fa.after_builder_name sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem system_slab_keeps_builder_pair {F}(s t:state 64 F)lo buf (hp top:word 64) p:
code s=guest_table ->reached sys_body s p t ->sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->
initialized_builder_tables s lo buf builder_rows ->slab_kept lo buf s t ->
memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->named_builder_indices_apart t.
Proof.
intros C At Low Fit Built Keep Dom Byte Grow.
destruct(initialized_builder_index_pair s lo buf hp Low Fit Built)as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Move:forall r,instance_ready s hp r ->(forall b n,instance_segments r b n ->w2n lo<=w2n b /\ w2n b+n<=w2n buf) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Span;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a S Cell;pose proof(Span b n S);unfold contained_word in Cell;apply Keep;lia. }
pose proof(Sa (table_address ac)88 (or_introl(conj eq_refl eq_refl)))as LA.
pose proof(Ss (table_address st)88 (or_introl(conj eq_refl eq_refl)))as LS.
assert(Ar:instance_ready t top ac)by(apply(Move ac Ra);intros b n S;pose proof(Sa b n S);lia).
assert(Sr:instance_ready t top st)by(apply(Move st Rs);intros b n S;pose proof(Ss b n S);lia).
intros h a b Ptr N0 N1 R0 R1.
rewrite(proj2(reached_keeps_key _ _ (proj1 system_account_index_name) _ _ _ _ C (proj2 system_account_index_name) At)),Na in N0.
rewrite(proj1(system_reached_builder_globals s t p C At)),Ns in N1.
assert(a=ac)by(apply(reusable_address_unique t h top a ac(fresh_instance_is_reusable t h a R0)(fresh_instance_is_reusable t top ac Ar));now injection N0).
assert(b=st)by(apply(reusable_address_unique t h top b st(fresh_instance_is_reusable t h b R1)(fresh_instance_is_reusable t top st Sr));now injection N1).
subst a b;intros x k y l X Y;left;pose proof(Sa x k X);pose proof(Ss y l Y);lia.
Qed.
End Qz1a4a.

Module Qz1a4b.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1a4a Qz1a44 Qz1a40 Qz1a37 Qz1a22 Qz1a43 Qza12 Qz13fc Qz1a0 Qz769 Qz12c Qz819.
Open Scope N_scope.

Lemma builder_pair_from_origins {F}(s t:state 64 F):
builder_index_origin s t ->storage_index_origin s t ->named_builder_indices_apart s ->named_builder_indices_apart t.
Proof.
intros Ac St Old h a b P N M A B;destruct(Ac h a P A N)as(h0 & H & R & G);destruct(St h b P M B)as(h1 & H1 & G1 & R1).
unfold heap_ptr_at in H,H1;rewrite H in H1;injection H1 as <-;exact(Old h0 a b H G G1 R R1).
Qed.

Definition scan_index_separation {F}(s:state 64 F)bs :=
named_builder_indices_apart s /\ named_storage_index_apart s (load_table(memory s)bs 72).

Lemma scan_index_separation_from_coverage {F}(s t:state 64 F)bs:
storage_index_origin s t ->
(forall h item,heap_ptr_at t h ->instance_ready t h item ->
gas_cell t bs 72=Word(table_address item) \/ FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address item)) ->
forall W,account_index_tables_covered s bs W ->forall b len,instance_segments item b len ->W b len) ->
(exists tab,gas_cell t bs 72=Word tab) ->
scan_index_separation s bs ->scan_index_separation t bs.
Proof.
intros Origin Advance (tab & Cell) (Names & Block).
assert(Transfer:forall h st r,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready t h st ->instance_ready t h r ->(gas_cell t bs 72=Word(table_address r) \/ FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r))) ->builder_indices_apart r st).
{ intros h st r P Name Rs Rr Select;destruct(Origin h st P Name Rs)as(h0 & H & N & Ready).
intros b len c k S T.
refine(Advance h r P Rr Select (fun b len=>forall c k,instance_segments st c k ->segment_apart b len c k) _ b len S c k T).
Unshelve. intros p ac Hp A Choice.
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
intros b0 n0 S0 c0 k0 T0;destruct Choice as[C|G];[|exact(Names h0 ac st H G N A Ready b0 n0 c0 k0 S0 T0)].
assert(Eq:table_address ac=load_table(memory s)bs 72)by(change(table_address ac=theWord(gas_cell s bs 72));now rewrite C).
exact(Block h0 st ac H N Ready A Eq b0 n0 c0 k0 S0 T0). }
split.
- intros h ac st P Na Ns A B;exact(Transfer h st ac P Ns B A (or_intror Na)).
- intros h st r P N B A Eq;apply(Transfer h st r P N B A);left.
change(table_address r=theWord(gas_cell t bs 72))in Eq;rewrite Cell in Eq;cbn in Eq;now rewrite Eq.
Qed.
End Qz1a4b.

Module Qz1a4c.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1773 Qz1900 Qz1770 Qz1902.
Import Qz1903 Qz18c1 Qz9a9 Qze0f Qz15e4 Qz9f1 Qza0 Qz848 Qzb.
Import Qz1a29 Qzd0f Qz9cc.
Import SourceSemantics Parameters.
Import Qz18e8 Qz1a2a Qz18e9 Qz8a6 Qz2be Qz9f8 Qz45e Qz26 Qz7ca Qza14.
Import Qz18cb Qz19cc Qz1a2c Qz1a29 Qz18e6 Qz18c1 Qzd0f.
Import Qz1a2d Qz1a2e Qz176a.
Import Qz1a2f Qz19f9 Qz19cd Qza12 Qz819 Qz1a0.
Import Qz1a32 Qz1a33 Qz1a34 Qz13fc.
Import Qz1a26 Qz1a36 Qz197e Qz1a37 Qz1a39 Qz1a3e Qz1a3f Qz1a45 Qz1a46 Qz1a4b Qz1a40 Qz769 Qz1a44 Qz1a4a.
Lemma block_pointer_from_runtime {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->exists tab,gas_cell s bs 72=Word tab.
Proof.
intros(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _).
destruct(row_binding_member s bs _ _ account_index_table Rows ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & _ & (S & _)).
exists(table_address q);exact(proj2 S).
Qed.
Lemma scan_index_separation_frame {F}(s t:state 64 F)bs:
state_frame t=state_frame s ->scan_index_separation s bs ->scan_index_separation t bs.
Proof.
intros E (A & B);split;[exact(builder_pair_from_origins s t (builder_index_origin_frame s t E)(storage_index_origin_frame s t E) A)|].
change(named_storage_index_apart t (load_table(memory(state_frame t))bs 72));rewrite E;exact(named_storage_apart_frame s t _ E B).
Qed.
Theorem initialized_prior_account_indexed_scan input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
storage_index_origin s t /\named_storage_index_span t dir buf /\ scan_index_separation t bs /\ load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\builder_index_origin s t /\block_index_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(storage_index_origin_frame s t Eq)|]. split;[exact(named_storage_span_frame s t dir buf Eq Span)|split;[exact(scan_index_separation_frame s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>load_table(memory z)tx 40) Eq)|]]].
exists X;split;[auto|];split;[exact(lookup_coverage_same_frame s t bs tx msg owns X Eq)|];split;[exact(builder_index_origin_frame s t Eq)|split;[exact(block_index_covered_frame s t bs X Eq Cover)|]];exact(indexed_storage_ownership_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in Hp;now rewrite Entry in Hp|change(instance_ready(state_frame en)hp r)in R;now rewrite Entry in R|change(gas_cell(state_frame en)bs 72=Word(table_address r))in S;now rewrite Entry in S]. }
destruct(account_read_mark_indexed_scan en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE (named_storage_span_frame s en dir buf Entry Span)(proj2(scan_index_separation_frame s en bs Entry InitialSep)) Exec)as(OriginM & SpanM & ApartM & WM & Y & Ext & Reg & Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec)as Am.
pose proof(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(account_witness_indexed_scan input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (Ext _ _ Xprefix) Wide (indexed_storage_ownership_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(named_storage_span_frame fin before dir buf Next SpanM) RunW ltac:(lia))as(Done & OriginW & SpanW & WW).
assert(SepF:scan_index_separation fin bs)by(exact(conj(builder_pair_from_origins en fin Am OriginM (proj1(scan_index_separation_frame s en bs Entry InitialSep))) ApartM)).
assert(SepW:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage before last bs OriginW);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Done))|exact(scan_index_separation_frame fin before bs Next SepF)].
intros h r P0 R0 [B0|N0] W Older.
- destruct(Bw h r P0 R0 B0)as(h0 & Ptr & R & B1);exact(Older h0 r Ptr R (or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0 & Ptr & R & N1);exact(Older h0 r Ptr R (or_intror N1)). }
split;[exact(storage_index_origin_trans s en _ (storage_index_origin_frame s en Entry) (storage_index_origin_trans en fin _ OriginM (storage_index_origin_trans fin before _ (storage_index_origin_frame fin before Next) (storage_index_origin_trans before last _ OriginW (storage_index_origin_frame last t Exit)))))|].
split;[exact(named_storage_span_frame last t dir buf Exit SpanW)|split;[exact(scan_index_separation_frame last t bs Exit SepW)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;change(load_table(memory last)tx 40=load_table(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(account_mark_lookup_coverage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me (proj1 Te)(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(lookup_coverage_same_frame s en bs tx msg owns X Entry Cs) Ext Block Exec)as Cf.
apply(lookup_coverage_same_frame last t bs tx msg owns Y Exit).
exact(account_witness_keeps_lookup_coverage input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia) Y (lookup_coverage_same_frame fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(builder_index_origin_trans s en t (builder_index_origin_frame s en Entry)(builder_index_origin_trans en fin t _ (builder_index_origin_trans fin before t (builder_index_origin_frame fin before Next)(builder_index_origin_trans before last t _ (builder_index_origin_frame last t Exit))))).
- exact(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec).
- exact(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia)). }
split.
{ apply(block_index_covered_frame last t bs Y Exit);intros hp r H R S.
destruct(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia) hp r H R S)as(h0 & P0 & R0 & S0).
exact(block_index_covered_frame fin before bs Y Next Block h0 r P0 R0 S0). }
exact(indexed_storage_ownership_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
End Qz1a4c.

Module Qz1a4d.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qza0c Qz1a3e Qz1a3c.
Example vector_storage_index_closed:forallb(Qz257.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_vector_keeps_indexed_storage_registration {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
registered_scan_with z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X z dir packet).
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
pose proof(scan_keeps_registered_tables start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained)as Next.
destruct Input as(Runtime & Cat).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd vector_bodies)by(change(List.In cmd(map snd account_vector_targets));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key (builder_index_name flag)vector_index_family cmd=true).
{ intros [];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(proj1 Next)|].
eapply transport_growing_packet_catalog;[exact Cat|exact Dom|exact Byte|exact(run_keeps_key _ _ vector_index_closed (cmd,u) Code (Ks false) _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep ((Packet & Warm) & Storage & ix & Named & Width & Ready & Safe).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & Msg & Top & _).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(scan_catalog_key_operand u tx h old fresh _ parts records zones T G Sep Key)as Operand.
destruct(storage_vector_function start en u z cmd h dir parts records zones rv X packet Body M Base Root (reached_trans _ _ _ _ _ _ Build Here) Storage Dir
ltac:(intros key K;destruct(Operand key K);auto) Run)as(top & more & rs & zs & Grow & Step & End & Done).
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
- split;[exact(proj1(registered_packet_after_growth u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End))|].
exact(catalog_warm_rows_after_growth u z h top dir parts records zones more rs zs msg Dir Step (proj1 Grow) Dom Byte Warm Keep).
- split;[exact Done|exists ix];split;[rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named|split;[exact Width|split]].
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame u z h top _ _ _ (table_lanes ix) _ Live (proj1 Grow) W eq_refl Dom Byte).
intros p len a S C;exact(Keep p len a (Safe p len S) C).
+ intros p len S;exact(catalog_protected_region_after_growth h _ _ _ _ _ _ _ _ (Safe p len S)(proj2(instance_span u h ix p len Ready S))Step).
Qed.
End Qz1a4d.

Module Qz1a4e.
Import Qz1a40.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz19cd Qz19f9 Qz19fc Qz1a0a.
Import Qza0c Qz1a3e Qz1a3c.
Import Qz1a4d Qz1a39 Qz769.
Theorem account_vector_storage_index_span {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
named_storage_index_span u dir buf ->storage_index_origin u z /\ named_storage_index_span z dir buf /\load_table(memory z)tx 40=load_table(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime & Cat).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd vector_bodies)by(change(List.In cmd(map snd account_vector_targets));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key (builder_index_name flag)vector_index_family cmd=true).
{ intros [];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & Storage & ix & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & Max & BT & TF & FM & MF & FP & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_preserves_catalog_instance start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand (conj Ready60 Guard))
as(top & more & rs & zs & Grow & Step & End & Live & GuardT).
split;[exact(storage_index_origin_from_row u z hp top ix H Named Ready60 ltac:(rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named) Live)|].
split.
- apply(named_storage_index_span_from_instance z dir buf top ix);[rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand)as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
unfold load_table;rewrite(Keep tx 72 _ (proj1(proj2 Regions)));[reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
Qed.
End Qz1a4e.

Module Qz1a4f.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz1a4c Qz1a39 Qz1a3e Qz1a3f Qz1a45 Qz1a4b Qz1a40 Qz769 Qz1a4e Qz1a4d.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b len,instance_segments st b len ->X b len.
Lemma named_storage_coverage_origin {F}(s t:state 64 F)(X Y:word 64->N->Prop):
storage_index_origin s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h & P & G & Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qz1a38 Qz1a18.
Lemma first_beacon_storage_index_coverage {F}(s:state 64 F)dir buf packet:
initial_physical_storage_index s dir buf packet ->named_storage_index_covered s(first_beacon_physical_regions s dir buf packet).
Proof.
intros(h & ix & H & Named & Width & Ready & Guard) hp st P N R b len Seg.
assert(st=ix)by(apply(reusable_address_unique s hp h st ix (fresh_instance_is_reusable s hp st R)(fresh_instance_is_reusable s h ix Ready));rewrite Named in N;now injection N).
subst st;exact(proj2(proj2(Guard b len Seg))).
Qed.
Definition indexed_account_scan_state {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) /\
named_storage_index_span u dir buf /\scan_index_separation u bs /\w2n buf<=w2n(load_table(memory u)tx 40) /\named_storage_index_covered u X.
Lemma indexed_account_scan_frame {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame v=state_frame u -> indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
indexed_account_scan_state v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E (Reg & Span & S & Ptr & Cov);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(named_storage_span_frame u v dir buf E Span)|split;[exact(scan_index_separation_frame u v bs E S)|]]].
split;[change(w2n buf<=w2n(load_table(memory(state_frame v))tx 40));now rewrite E|exact(named_storage_coverage_origin u v X X (storage_index_origin_frame u v E)(fun _ _ H=>H) Cov)].
Qed.
End Qz1a4f.

Module Qz1a50.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import Qzb Qz2ef Qz1e3 Qz1dd Qzf.
Import finite_map.
Import Qzd81 Qzdff Qza0 Qz819 Qz1210 Qz197e Qzf20 Qz166b Qza12 Qzd7b Qz145a Qzf0f Qzd78 Qz848 Qz84d Qz1a0 Qz12c Qz1bd Qz13fc Qz19d3 Qz1d0 Qz1e Qz15 Qz13fb Qz9b Qza0c Qz3c6.
Open Scope N_scope.

Lemma segment_apart_from_word_cover (base other:word 64) len size (X:word 64->N->Prop):
8<=len ->w2n base+len<=dimword 64 ->0<size ->
(forall a,contained_word base len a ->exists b n,X b n /\contained_word b n a) ->
(forall b n,X b n ->segment_apart b n other size) ->segment_apart base len other size.
Proof.
intros Min End Pos Cover Away.
set(x:=N.max(w2n base)(N.min(w2n other)(w2n base+len-8))).
assert(B:w2n(n2w x:word 64)=x)by(rewrite w2n_n2w,N.mod_small;unfold x;lia).
destruct(Cover (n2w x) ltac:(unfold contained_word;rewrite B;unfold x;lia))as(p & cap & Own & Word).
specialize(Away p cap Own);unfold contained_word in Word;rewrite B in Word;unfold x in Word;unfold segment_apart in *;lia.
Qed.
Lemma block_row_apart_from_covered_index {F}(s t:state 64 F)bs tx msg fence first region X hp top r st:
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s bs 72=Word(table_address r) ->
instance_ready t top st ->apart_from X st ->apart_from(instance_segments r)st.
Proof.
intros(h & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) Cover H R Field Ready Apart.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & E & (_ & Slot) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q J)) R);change(gas_cell s bs 72=Word(table_address q))in Slot;rewrite Field in Slot;now injection Slot);subst q.
destruct R as(L & W & Wide & Live);destruct Ready as(Lt & Wt & Sz & Ct).
intros b n c k Seg Other;destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b n Seg)as(_ & Mn & Fit).
pose proof(table_contents_segments t top _ _ _ _ Ct Lt Sz c k Other)as(_ & Mk & _).
apply(segment_apart_from_word_cover b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Apart p len c k O Other)].
intros a Cell;eapply(Cover hp os fs ws H Bl Tr Wa Gr);right;right;right;exists r,b,n;auto.
Qed.

Definition row_apart_from_storage_index {F}(s:state 64 F)row:=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->apart_from(instance_segments row)ix.
Lemma row_apart_storage_frame {F}(s t:state 64 F)row:
state_frame t=state_frame s ->row_apart_from_storage_index s row ->row_apart_from_storage_index t row.
Proof.
intros E Old h ix P N R;apply(Old h ix);[change(heap_ptr_at(state_frame t)h)in P;now rewrite E in P|change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in N;now rewrite E in N|change(instance_ready(state_frame t)h ix)in R;now rewrite E in R].
Qed.
Theorem allocation_block_row_separation {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X r:
mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached Qz15.entry_call initial(index_record_alloc true)s ->
heap_ptr_at s hp ->alignment.aligned 3 hp ->w2n hp<=w2n heap_limit ->Parameters.sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->alignment.aligned 3 buf ->has_word s(mlstring.strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
reusable_instance_ready s hp r ->gas_cell s bs 72=Word(table_address r) ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->row_apart_from_storage_index t r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover R Field Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & P & A & Grow & next & Name & Width & Ready & Apart) & _).
intros h ix _ N Ri;assert(ix=next)by(apply(reusable_address_unique t h top ix next(fresh_instance_is_reusable t h ix Ri)(fresh_instance_is_reusable t top next Ready));rewrite Name in N;now injection N).
subst ix;refine(block_row_apart_from_covered_index s t bs tx msg fence first region X hp top r next Tables Cover H R Field Ready _).
intros b n c k Z Seg;exact(Apart b n c k (or_introl Z) Seg).
Qed.
End Qz1a50.

Module Qz1a51.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Import Qz1a15 Qza0c.
Theorem storage_workspace_after_block_mark {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall p,((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address p))) ->gas_cell s bs 72<>Word(table_address p) ->unchanged_index_header s t(table_address p)) ->
(forall hp top r q,heap_ptr_at s hp ->heap_ptr_at t top ->instance_ready s hp r ->instance_ready t top q ->
gas_cell s bs 72=Word(table_address r) ->table_address q=table_address r ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
account_scan_workspace t bs tx buf arr msg owns(read_mark_regions s t X).
Proof.
intros (Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Span & Name & Width & Start & Ready & Rest)
(_ & top & ps & rs & zs & oldt & fresht & it & Pt & Dt & Bt & Tt & Gt & StrongT & RestT) ((Key & TxCoverage) & Buf & Prefix & Index & Cover) Bs Tx Msg NameEq Peer Reloc.
set(Y:=read_mark_regions s t X);assert(Ext:forall b len,X b len ->Y b len)by(intros;now left).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & mark & ys & E & Slot & _).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
pose proof(Strong mark(in_or_app _ _ _ (or_introl Old))(or_introl Old))as R.
pose proof(proj2 Slot)as Field;change(gas_cell s bs 72=Word(table_address mark))in Field.
destruct(row_binding_member t bs _ _ account_index_table Bt Member)as(xs1 & qt & ys1 & E1 & SlotT & _).
assert(OldT:List.In qt oldt)by(rewrite E1;apply in_elt).
pose proof(StrongT qt(in_or_app _ _ _ (or_introl OldT))(or_introl OldT))as Rt.
pose proof(proj2 SlotT)as FieldT;change(gas_cell t bs 72=Word(table_address qt))in FieldT.
pose proof(Bs account_index_table Member)as Bs72;change(gas_cell t bs 72=gas_cell s bs 72)in Bs72.
assert(Eq:table_address qt=table_address mark)by congruence.
assert(CoverMark:forall h q,reusable_instance_ready t h q ->table_address q=table_address mark ->forall b len,instance_segments q b len ->Y b len).
{ intros h q Q Loc;assert(q=qt)by(apply(reusable_address_unique t h top q qt Q(fresh_instance_is_reusable t top qt Rt));congruence).
subst q;exact(read_mark_relocated_segments s t hp top X mark qt H Pt Rt Eq (Reloc hp top mark qt H Pt R Rt Field Eq)(Index hp mark H R(or_introl Field))). }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
assert(Class:forall p q h,(List.In p((os++fs)++ws) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address p))) ->reusable_instance_ready s hp p ->reusable_instance_ready t h q ->table_address q=table_address p ->
q=p \/forall b len,instance_segments q b len ->Y b len).
{ intros p q h Track P Q Loc;destruct(classical_dec(table_address p=table_address mark))as[Same|Diff].
- right;apply(CoverMark h q Q);congruence.
- left;apply(unchanged_row_header_identity s t hp h p q P Q Loc);apply Peer;[destruct Track as[J|N];[left;exists os,fs,ws;auto|now right]|congruence]. }
assert(Ct:covers_runtime_lookup t bs tx msg owns Y)by(exact(lookup_coverage_row_changes s t bs tx msg owns hp os fs ws X Y H Bl Tr Wa Gr Cover Ext Bs Tx Msg
(fun p q h J _ Q Eq=>Class p q h(or_introl J)(proj1(proj1 Gr p J)) Q Eq))).
refine(conj(conj(Ext _ _ Key) _)(conj(Ext _ _ Buf)(conj(Ext _ _ Prefix)(conj _ Ct)))).
- intros h q Ph Q FieldHere;set(sp:=Build_record_table 40 52 56 8);assert(InS:List.In sp tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ sp Tr InS)as(us & p & vs & Ex & Fs & _).
assert(J:List.In p((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Ex;apply in_elt).
pose proof(proj1(proj1 Gr p J))as P;pose proof(proj2 Fs)as F0;change(gas_cell s tx 40=Word(table_address p))in F0.
pose proof(Tx sp InS)as Same;change(gas_cell t tx 40=gas_cell s tx 40)in Same.
destruct(Class p q h(or_introl J) P Q ltac:(congruence))as[->|New];[intros b len I;apply Ext;exact(TxCoverage hp p H P F0 b len I)|exact New].
- intros h q Ph Q [Post|Post].
+ apply(CoverMark h q(fresh_instance_is_reusable t h q Q));congruence.
+ assert(EqI:table_address q=table_address ix)by(rewrite NameEq,Name in Post;now injection Post).
destruct(Class ix q h(or_intror Name)(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t h q Q)EqI)as[->|New];[intros b len I;apply Ext;exact(Index hp ix H Ready(or_intror Name)b len I)|exact New].
Qed.
End Qz1a51.

Module Qz1a52.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Import Qz1a15 Qza0c.
Import Qz1a51 Qz145b.
Theorem storage_workspace_from_returned_read_row {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall p,((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address p))) ->gas_cell s bs 72<>Word(table_address p) ->unchanged_index_header s t(table_address p)) ->
heap_ptr_at s cap ->retained_read_row s cap bo output bs row ->
(exists top q,heap_ptr_at t top /\table_address q=table_address row /\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t top bo output bs q) ->
account_scan_workspace t bs tx buf arr msg owns(read_mark_regions s t X).
Proof.
intros S T W Bs Tx Msg Name Peer H Row(top & new & Pt & Addr & Loc & Ret).
apply(storage_workspace_after_block_mark s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X S T W Bs Tx Msg Name Peer).
intros hp h r q Hr Hq Ri Qi Field E.
assert(hp=cap)by(unfold heap_ptr_at in H,Hr;rewrite H in Hr;now injection Hr);subst hp.
destruct Row as(_ & (_ & Field0) & _ & _ & _ & Ready & _).
assert(r=row)by(apply(reusable_address_unique s cap cap r row(fresh_instance_is_reusable s cap r Ri)Ready);congruence);subst r.
destruct Ret as(_ & _ & _ & _ & _ & ReadyT & _).
assert(q=new)by(apply(reusable_address_unique t h top q new(fresh_instance_is_reusable t h q Qi)ReadyT);congruence);now subst q.
Qed.
End Qz1a52.

Module Qz1a53.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Import Qza0c.
Import Qz13fa Qz166b Qz84b Qz1a52 Qz145b Qz1a15 Qz257 Qz143c.
Definition storage_peer_region {F}(s:state 64 F)bs tx msg b len:Prop:=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/
exists p, b=table_address p /\len=88 /\gas_cell s bs 72<>Word b /\
((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:
forallb(Qz257.entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name(function_body guestFn_idx_start_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem storage_workspace_from_peer_words {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output rv:
mapped s ->evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
owns_kept(storage_peer_region s bs tx msg)s t ->
heap_ptr_at s cap ->retained_read_row s cap bo output bs row ->
(exists top q,heap_ptr_at t top /\table_address q=table_address row /\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t top bo output bs q) ->
account_scan_workspace t bs tx buf arr msg owns(read_mark_regions s t X).
Proof.
intros M Run S T W Keep H Row Ret.
pose proof(proj1 S)as(h & os & fs & ws & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
assert(Word:forall p len off,storage_peer_region s bs tx msg p len ->off+8<=len ->w2n p+len<=dimword 64 ->gas_cell t p off=gas_cell s p off).
{ intros p len off Reg Bound Fit;unfold gas_cell;apply(Keep p len _ Reg);unfold contained_word;rewrite frame_slot_offset by lia;lia. }
eapply(storage_workspace_from_returned_read_row s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output S T W);try eassumption.
- intros spec J;apply(Word bs 80);[left;auto| |pose proof(w2n_lt tx);lia].
apply in_app_or in J as[J|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ J)|reflexivity].
- intros spec J;apply(Word tx 72);[right;left;auto| |pose proof(w2n_lt fence);lia].
unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity.
- intros spec J;apply(Word msg 176);[right;right;left;auto| |pose proof(w2n_lt first);lia].
destruct J as[<-|[<-|[]]];vm_compute;discriminate || reflexivity.
- destruct storage_index_keeps_account_index as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 M)AtKey _ _ Run).
- intros p Track Apart a C;apply(Keep(table_address p)88 a);[right;right;right;exists p;auto|exact C].
Qed.
End Qz1a53.

Module Qz1a54.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Import Qza0c.
Import Qz13fa Qz166b Qz84b Qz1a52 Qz145b Qz1a15 Qz257 Qz143c.
Import Qz1a53 Qz1a37 Qz769.
Lemma storage_peer_account_origin {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
owns_kept(storage_peer_region s bs tx msg)s t ->builder_index_origin s t.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Span & Name & Width & Start & Ready & _) Names Keep h q P R N.
rewrite Names,Name in N;injection N as Eq.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Bl Member)as(xs & mark & ys & E & Slot & W & Str).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
assert(Im:List.In mark(old++fresh))by(apply in_or_app;now left).
assert(Away:gas_cell s bs 72<>Word(table_address ix)).
{ intro Bad;pose proof(proj2 Slot)as Field;change(gas_cell s bs 72=Word(table_address mark))in Field.
assert(mark=ix)by(apply(reusable_address_unique s hp hp mark ix (proj1(proj1 G mark Im))(fresh_instance_is_reusable s hp ix Ready));congruence).
subst mark;change(table_bytes ix=20)in W;lia. }
assert(Q:q=ix).
{ apply(unchanged_row_header_identity s t hp h ix q (fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t h q R));[congruence|].
intros a C;apply(Keep (table_address ix)88 a);[right;right;right;exists ix;auto 8|exact C]. }
subst q;exists hp;auto.
Qed.
End Qz1a54.

Module Qz1a55.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1a50 Qz1a54 Qz1a4b Qz1a4a Qz1a43 Qz1a44 Qz1a37 Qz769 Qzd81 Qzf0f Qz145a Qza12 Qz12c Qz1a0 Qz13fc Qz9b Qza0c Qz819.
Open Scope N_scope.

Theorem updated_storage_index_separation {F}(s t:state 64 F)bs hp top ix next old q:
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
gas_cell s bs 72=Word(table_address old) ->instance_ready s hp old ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address next)) ->instance_ready t top next ->
table_address next=table_address ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
gas_cell t bs 72=Word(table_address q) ->reusable_instance_ready t top q ->
(q=old \/row_apart_from_storage_index t q) ->builder_index_origin s t ->scan_index_separation s bs ->
scan_index_separation t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class A (Pair & Block).
assert(Identify:forall h st,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready t h st ->st=next).
{ intros h st N R;apply(reusable_address_unique t h top st next(fresh_instance_is_reusable t h st R)(fresh_instance_is_reusable t top next Rnext));rewrite Nt in N;now injection N. }
split.
- intros h a st H Na Ns Ra Rs;rewrite(Identify h st Ns Rs).
destruct(A h a H Ra Na)as(h0 & P0 & Ra0 & Na0);unfold heap_ptr_at in P0,P;rewrite P in P0;injection P0 as <-.
apply builder_indices_apart_sym;apply(builder_indices_apart_relocate s t hp top ix a next Ra0 Rnext Loc Move).
exact(builder_indices_apart_sym a ix (Pair hp a ix P Na0 Nx Ra0 Rx)).
- intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(table_address r=theWord(gas_cell t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(reusable_address_unique t h top r q(fresh_instance_is_reusable t h r Rr)Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite <-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply builder_indices_apart_sym;apply(builder_indices_apart_relocate s t hp top ix old next Rold Rnext Loc Move).
apply builder_indices_apart_sym;apply(Block hp ix old P Nx Rx Rold);change(table_address old=theWord(gas_cell s bs 72));now rewrite Read.
Qed.
End Qz1a55.

Module Qz1a56.
Import Qz176f Qz1210.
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
Import Qz1476 Qz819 Qz1bd Qz1a0 Qz96 Qza12 Qz3c6 Qz7b0 Qz7b1 Qz15 Qz1e Qzd Qzf Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1548 Qz14d2 Qz1541 Qz1546 Qz1539 Qz14d1 Qz153b Qz1509 Qz14d4 Qz1508 Qz14d3 Qz80b Qz1501 Qz147d Qz14a5 Qz1551 Qz14a6 Qz9f1 Qz13fb Qz7b2.
Open Scope N_scope.
Import Qz1763 Qzf20 Qz156a Qz89e Qzc45 Qz848 Qzd7b Qz1bd Qz1564 Qzd77 Qz1523 Qz1509 Qzc42 Qz84d Qzd81 Qz81c Qz1445 Qz1508 Qzf0f Qz12c Qz145a Qzd78.
Import Qz1505 Qz176a Qz1764 Qz1768.
Import Qz176b Qz1552 Qz1562 Qz14eb Qz14f9 Qz1541.
Import Qz176e Qz176d Qz176c Qz1547 Qz1480 Qz13fc Qz1769 Qz257 Qz1459 Qz14ff.
Import Qz1770 Qz1772 Qzd80 Qz1507.
Import Qz1773 Qz18c1 Qz19c9 Qz15e1 Qz10bb Qz12f2 Qz1029 Qz7f8 Qz7f7.
Import Qz19ca Qz19cb Qz18cb Qz19cc.
Import Qz19cd Qz19f9.
Import Qz1a19.
Import Qz1a22 Qz1a24.
Import Qz1a26 Qz197e Qz1a27.
Import Qz1a28 Qz197f Qz1a25 Qz1a23 Qzc4.
Import Qz1a4f Qz1a40 Qz1a4b Qz1a4c Qz1a55 Qz1a3e Qz1a3f Qz769 Qz166b.
Definition storage_index_header_floor {F}(s:state 64 F)(bs:word 64):=
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->w2n bs<=w2n(table_address ix).
Definition indexed_storage_loop_state {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
registered_scan_with s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X s dir packet) /\
named_storage_index_covered s X /\scan_index_separation s bs /\storage_index_header_floor s bs.
Lemma storage_index_header_origin {F}(s t:state 64 F)bs:
storage_index_origin s t ->storage_index_header_floor s bs ->storage_index_header_floor t bs.
Proof. intros Orig Bound h ix P N R;destruct(Orig h ix P N R)as(h0 & H & G & Ready);exact(Bound h0 ix H G Ready). Qed.
Lemma indexed_storage_loop_frame {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame t=state_frame s ->indexed_storage_loop_state s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
indexed_storage_loop_state t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E (Reg & Cov & Sep & Floor);pose proof(storage_index_origin_frame s t E)as O.
exact(conj(indexed_storage_ownership_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)(conj(named_storage_coverage_origin s t X X O(fun _ _ A=>A) Cov)(conj(scan_index_separation_frame s t bs E Sep)(storage_index_header_origin s t bs O Floor)))).
Qed.
Theorem indexed_storage_writer_frame {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
indexed_storage_loop_state s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
registered_scan_with t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X t dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->owns_kept X s t ->
indexed_storage_loop_state t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros (Initial & Cov & Sep0 & Floor0) Done (_ & Buf & Prefix & Index & Cover) Nt Nf Keep.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
assert(Origin:storage_index_origin s t).
{ intros top q P N R;rewrite Nt,Nx in N;injection N as Eq.
assert(q=st)by(apply(unchanged_row_header_identity s t hp top st q(fresh_instance_is_reusable s hp st Rst)(fresh_instance_is_reusable t top q R));[congruence|intros a C;exact(Keep _ _ a(Cov hp st H Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C)]).
subst q;exists hp;auto. }
refine(conj Done(conj(named_storage_coverage_origin s t X X Origin(fun _ _ A=>A) Cov)(conj _ (storage_index_header_origin s t bs Origin Floor0)))).
apply(scan_index_separation_from_coverage s t bs Origin);[|exact(block_pointer_from_runtime t bs tx msg fence first owns (proj1 Done))|exact Sep0].
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & row & ys & Er & Bound & _).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:instance_ready s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
intros top q P R Select W CW;refine(account_index_covered_words s t hp bs row ix W H Rdy Ready (proj2 Bound) Name _ Nf _ _ CW top q P R Select).
- unfold gas_cell;destruct(Cover hp os fs ws H Bl Tr Warm Gr (bs+n2w 72)%w ltac:(left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia))as(b & len & O & C);exact(Keep b len _ O C).
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _ (or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _ (or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qz1a56.

Module Qz1a57.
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
Open Scope N_scope.
Import Qz9b.
Import Qz145a.
Import Qz166b.
Import Qz819.
Import Qz848.
Import Qza0.
Import Qz13fc.
Import Qzd81.
Import Qz1a0.
Import Qz1a56 Qz176f Qz1a25 Qzf0f Qzd8d Qz1210 Qz197e Qz1a28 Qz1a23 Qz1a3e Qz19cd Qz176e Qz1457 Qzc45 Qz89e Qz84d Qza12 Qz12c Qz96 Qz1bd.

(* S1-S3 for the live storage index against every reusable-ready block/tx row list: the
   address floor, apartness from the builder-protected segments and from the key buffer. *)
Definition storage_index_protected {F}(s:state 64 F)(bs tx buf arr:word 64):=
forall hp old fresh ix,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r) ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
w2n arr+128<=w2n(table_address ix) /\apart_from(builder_protected_segments bs tx(old++fresh))ix /\
apart_from(fun b len=>b=buf /\len=64)ix.

Lemma storage_index_protected_frame {F}(s t:state 64 F)bs tx buf arr:
state_frame t=state_frame s ->storage_index_protected s bs tx buf arr ->storage_index_protected t bs tx buf arr.
Proof.
intros E P hp old fresh ix H B T R G I.
change(heap_ptr_at(state_frame t)hp)in H;
change(List.Forall2(represents_block_row(state_frame t)bs)(block_rows++[account_index_table])old)in B;
change(List.Forall2(represents_block_row(state_frame t)tx)tx_rows fresh)in T;
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in G;
change(instance_ready(state_frame t)hp ix)in I;rewrite E in H,B,T,G,I.
assert(Dom:memaddrs s=memaddrs t)by(exact(f_equal(fun z=>memaddrs z)(eq_sym E))||(change(memaddrs(state_frame s)=memaddrs(state_frame t));now rewrite E)).
assert(Be:be s=be t)by(change(be(state_frame s)=be(state_frame t));now rewrite E).
assert(Mem:memory s=memory t)by(change(memory(state_frame s)=memory(state_frame t));now rewrite E).
refine(P hp old fresh ix H B T _ G I).
intros r In;destruct(R r In)as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Lemma reusable_rows_unique {F}(s:state 64 F)h1 h2 base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s h1 r) ->(forall r,List.In r ys ->reusable_instance_ready s h2 r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s h1 h2 r peer(Rx r(or_introl eq_refl))(Ry peer(or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);unfold gas_cell in A,B;congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma represents_list_kept {F}(s t:state 64 F)base specs xs(len:N):
memaddrs t=memaddrs s ->w2n base+len<dimword 64 ->(forall spec,List.In spec specs ->record_offset spec+8<=len) ->
(forall a,contained_word base len a ->memory t a=memory s a) ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row t base)specs xs.
Proof.
intros D Fit Off K X;induction X as[|spec r rest xs((M & G) & W) X IH];constructor.
- split;[split;[now rewrite D|]|exact W].
unfold gas_cell in *;rewrite K;[exact G|].
pose proof(Off spec(or_introl eq_refl));unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply IH;intros q I;apply Off;now right.
Qed.

Lemma block_offsets:forall spec,List.In spec(block_rows++[account_index_table]) ->record_offset spec+8<=80.
Proof. intros spec I;cbn[block_rows account_index_table List.app List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma tx_offsets:forall spec,List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

(* The generic storage-tail step: a step that keeps the owned cells X, with the loop state at both
   ends and the workspace at the start, keeps S1-S3. *)
Theorem storage_index_protected_step {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->
indexed_storage_loop_state u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->
storage_index_protected u bs tx buf arr ->storage_index_protected v bs tx buf arr.
Proof.
intros D Be Keep(Initial & Cov & _ & _)(_ & _ & _ & _ & Cover)Nt P hp' old' fresh' ix H' B' T' R' G' I'.
destruct Initial as(Runtime & hu & parts & records & zones & o0 & f0 & ix0 & Hu & Dir & B0 & T0 & G0 & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
(* the storage index at v is st *)
assert(Eix:ix=st).
{ apply(unchanged_row_header_identity u v hu hp' st ix(fresh_instance_is_reusable u hu st Rst)(fresh_instance_is_reusable v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C). }
subst ix.
(* the rows at v are the rows at u *)
destruct(runtime_group_snapshot u bs tx msg fence first hu owns Runtime Hu)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
pose proof Runtime as(h1 & o1 & f1 & w1 & Ph1 & _ & Max & BsFit & TxFit & FM & MF & FH & _).
unfold heap_ptr_at in Ph1,Hu;rewrite Hu in Ph1;injection Ph1 as <-.
assert(LCell:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a L;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a L)as(b & n & Xb & C);exact(Keep b n a Xb C). }
assert(Bv:List.Forall2(represents_block_row v bs)(block_rows++[account_index_table])os).
{ refine(represents_list_kept u v bs _ os 80 D _ block_offsets _ Bl);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(represents_block_row v tx)tx_rows fs).
{ refine(represents_list_kept u v tx _ fs 72 D _ tx_offsets _ Tr);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->reusable_instance_ready v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L & W & Wide & Content) & _).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(reusable_rows_unique v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(reusable_rows_unique v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
End Qz1a57.

Module Qz1a58.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qz193d Qz1a57 Qz145a Qzf0f Qza12 Qzc45 Qz89e Qz84d Qzd81 Qz9b Qz13fc Qz1a0 Qzd79 Qzd78.

(* P2 seed: S1-S3 from the separated storage index of the catalog pair, given fresh-ready row lists. *)
Theorem storage_index_protected_seed {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
separated_storage_index s bs pl rows n bo arr tx log region buf segments records zones ->
(exists hp old fresh,heap_ptr_at s hp /\List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh)) ->
storage_index_protected s bs tx buf arr.
Proof.
intros Sep(hp & old & fresh & H & B & T & G) hp' old' fresh' ix H' B' T' R' G' I'.
assert(hp'=hp)by(unfold heap_ptr_at in H,H';rewrite H in H';now injection H');subst hp'.
destruct(Sep hp old fresh H B T G)as(r & Name & _ & S1 & Ready & S2 & S3 & _).
assert(ix=r).
{ apply(reusable_address_unique s hp hp ix r(fresh_instance_is_reusable s hp ix I')(fresh_instance_is_reusable s hp r Ready));rewrite Name in G';now injection G'. }
subst ix.
assert(Rd:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q)by(intros q Iq;exact(fresh_instance_is_reusable s hp q(proj1(proj1 G q Iq)))).
assert(old'=old).
{ apply(reusable_rows_unique s hp hp bs _ old' old B' B);[intros q Iq;apply R';apply List.in_or_app;now left|intros q Iq;apply Rd;apply List.in_or_app;now left]. }
assert(fresh'=fresh).
{ apply(reusable_rows_unique s hp hp tx _ fresh' fresh T' T);[intros q Iq;apply R';apply List.in_or_app;now right|intros q Iq;apply Rd;apply List.in_or_app;now right]. }
subst old' fresh';exact(conj S1(conj S2 S3)).
Qed.
End Qz1a58.

Module Qz1a59.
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
Open Scope N_scope.
Import Qz9b.
Import Qz145a.
Import Qz166b.
Import Qz819.
Import Qz848.
Import Qza0.
Import Qz13fc.
Import Qzd81.
Import Qz1a0.
Import Qz1a56 Qz176f Qz1a25 Qzf0f Qzd8d Qz1210 Qz197e Qz1a28 Qz1a23 Qz1a3e Qz19cd Qz176e Qz1457 Qzc45 Qz89e Qz84d Qza12 Qz12c Qz1bd.

Import Qzdff Qz1a57 Qzf20 Qz1568 Qz1a58 Qz1997 Qz1949 Qzd77 Qz769 Qza0c Qz96.

(* The message tables can acquire free nodes on rollback. Only the storage
   index itself, outside the rollback set, needs a fresh tree witness. *)
Definition beacon_storage {F}(s:state 64 F)bs tx buf arr (fence:word 64):Prop:=
storage_index_protected s bs tx buf arr /\
exists hp ix, heap_ptr_at s hp /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\
forall b len,instance_segments ix b len ->w2n b+len<=w2n fence.

Definition beacon_runtime_pair {F}bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):Prop:=
runtime_tables_owning s bs tx msg fence first owns /\
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
beacon_storage s bs tx buf arr fence.

Lemma beacon_runtime_seed {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)s ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s.
Proof.
intros(Owned & hc & parts & records & zones & Dir & Snap & (Acc & Stor & Apart) & Floors & Bound & Regions & (Reads & Upper)).
split;[now apply seed_owned_runtime_tables|].
split.
- apply seed_runtime_catalog_before;exists hc,parts,records,zones.
exact(conj Dir(conj Snap(conj Acc(conj Floors(conj Bound(conj Regions Reads)))))).
- destruct Snap as(os & fs & B & T & G & _).
split;[exact(storage_index_protected_seed s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf parts records zones Stor
(ex_intro _ hc(ex_intro _ os(ex_intro _ fs(conj(proj1 Dir)(conj B(conj T G)))))))|].
destruct(Stor hc os fs(proj1 Dir)B T G)as(ix & Name & _ & _ & Ready & _).
exists hc,ix;exact(conj(proj1 Dir)(conj Name(conj Ready(Upper ix Name Ready)))).
Qed.

Lemma beacon_storage_keep {F}(u v:state 64 F)bs tx buf arr msg fence first owns:
runtime_tables_owning u bs tx msg fence first owns ->
beacon_storage u bs tx buf arr fence ->
memaddrs v=memaddrs u ->be v=be u ->
(forall h,heap_ptr_at u h ->heap_ptr_at v h) ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->
(forall h,heap_ptr_at u h ->forall a,w2n a+8<=w2n h ->
(w2n a+8<=w2n msg+176 \/exists b len,contained_word b len a /\
forall c k,owns c k ->segment_apart c k b len) ->memory v a=memory u a) ->
beacon_storage v bs tx buf arr fence.
Proof.
intros (hu & os & fs & ws & Hu & Al & Max & BsFit & TxFit & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _)
(P & h & st & H & Nx & Rst & Upper) D Be Hp Nt Keep.
assert(h=hu)by(unfold heap_ptr_at in H,Hu;rewrite Hu in H;now injection H);subst h.
specialize(Keep hu Hu).
assert(RstV:instance_ready v hu st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame u v hu hu _ _ _ (table_lanes st)_ Live(N.le_refl _) W eq_refl D Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold contained_word in C;apply Keep;[lia|left;lia]. }
split;[|exists hu,st;rewrite Nt;exact(conj(Hp hu Hu)(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st).
{ apply(reusable_address_unique v hp' hu ix st(fresh_instance_is_reusable v hp' ix I')(fresh_instance_is_reusable v hu st RstV)).
rewrite Nt,Nx in G';now injection G'. }
subst ix.
assert(LCell:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a [BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Keep;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- right;exists b,size;split;[exact Cell|intros c k O;exact(proj2(proj1 Gr r I)c k b size O Seg)]. }
assert(Bv:List.Forall2(represents_block_row v bs)(block_rows++[account_index_table])os).
{ refine(represents_list_kept u v bs _ os 80 D _ block_offsets _ Bl);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(represents_block_row v tx)tx_rows fs).
{ refine(represents_list_kept u v tx _ fs 72 D _ tx_offsets _ Tr);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->reusable_instance_ready v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L & W & Wide & Content) & _).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(reusable_rows_unique v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(reusable_rows_unique v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.

Import Qz15cf.
Lemma beacon_runtime_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
state_frame t=state_frame s ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros E (T & C & S).
destruct(runtime_catalog_message_frame s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E(conj T C))as(T' & C').
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep s t bs tx buf arr msg fence first owns T S).
- exact(f_equal (@memaddrs 64 F) E).
- exact(f_equal (@be 64 F) E).
- intros h H;change(heap_ptr_at(state_frame t)h);now rewrite E.
- exact(f_equal(fun z=>FLOOKUP(globals z)(builder_index_name true))E).
- intros h H a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qz1a59.

Module Qz1a5a.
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
Import Qzeed.
Import Qzd77 Qz13fd Qz17aa Qzf20 Qz1568 Qz819 Qzd78 Qz13fc.
Theorem catalog_from_older_heap {F}(s t:state 64 F)(top:word 64)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
heap_ptr_at s top -> (forall a,w2n a+8<=w2n top ->memory t a=memory s a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M D Byte Keys Htop Words Cover Tables Cat.
pose proof Tables as(hp & os & fs & ws & Hp & Al & Max & BsT & TF & FM & MT & TH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(E:top=hp)by(unfold heap_ptr_at in Htop,Hp;rewrite Hp in Htop;injection Htop as E;exact(eq_sym E)). subst top. rename Words into Old.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Hp).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;right;now left).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;right;right;now left).
split.
- exact(reserved_tables_across_older_frame s t bs tx msg fence first hp hp owns Tables Hp Ptr Al (conj(N.le_refl _)Max)B T D Byte Old).
- apply(older_frame_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor ceiling hp hp M Cat Hp Ptr(N.le_refl _)ltac:(lia) BsT);try assumption.
* apply Keys;right;right;right;now left.
* apply Keys;right;right;right;right;now left.
Qed.
End Qz1a5a.

Module Qz1a5b.
Import Qz1992.
Import Qz47c Qz1990 Qz1993 Qz1988 Qzd6c.
Import Parameters.
Import Qz280.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz47d Qzf54 Qz47e Qz2de Qzf4f Qz206 Qzb Qz12c Qzd8c Qzd80 Qzd77 Qz13fc Qz1a0 Qz257 Qza0 Qzf Qz1d0 Qz1dd Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1994 Qz1999 Qz1997 Qz2ef Qz1928 Qz199c Qz1684 Qz13fa Qz257 Qz47e Qzf54 Qz200 Qz206 Qz2c4.
Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1928 Qz2de Qz12c.
Import Qz19b7 Qz118b Qz19b9 Qz96 Qz19c8.
Import Qz1a59 Qzf20 Qz1a5a Qz199b.
(* Both writer callbacks may use the ordering facts at the incoming state. *)
Theorem placed_beacon_driver_joint {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log buf cell directory floor msg fence first owns address lo(Q:state 64 F->Prop):
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
let Live:=beacon_live bs pl rows n bo arr tx log buf address msg fence first lo in
let Exit:=beacon_returned bs pl rows n bo arr tx log buf address msg fence first lo in
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->Live s ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->G s ->Q s ->driver_stack_placed s ->
(forall x y,memory y=memory x ->Q x ->Q y) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->Q x ->Q y) ->
(forall x y,reached driver s frame_finish_select x ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->lower<=clock y ->finish_origin s x y ->~simple_root_finish x ->G x ->driver_stack_placed x ->
Q x ->Live x ->((G y /\Q y) /\Exit y) /\(has_word y(strlit "go")(n2w 0) \/driver_stack_placed y /\Live y)) ->
(forall x y (op:word 8),reached driver s frame_dispatch_call x ->
eval x frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at x op ->evaluate(frame_dispatch_call,x)=(None,y) ->
lower<=clock y ->G x ->driver_stack_placed x ->Q x ->Live x ->(G y /\Q y) /\driver_stack_placed y /\(~rollback_priced_dispatch x ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(G t /\Q t) /\Exit t.
Proof.
intros G Live Result Low Before After Addr LS Cover M Start QS Stack QM QH Finish Dispatch Run Cut.
apply(synchronized_driver_return s t rv lower(fun u=>G u /\Q u)Live Result
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo)
(beacon_returned_frame bs pl rows n bo arr tx log buf address msg fence first lo)
(fun _ L=>or_introl L) M(conj(conj(conj Start QS)Stack)LS));[| | | | | |exact Run|exact Cut].
- intros x y Frame(Gx & Qx);split;[exact(beacon_runtime_frame x y bs pl rows n bo arr tx log buf cell directory msg fence first floor owns Frame Gx)|].
apply(QM x y);[change(memory(state_frame y)=memory(state_frame x));now rewrite Frame|exact Qx].
- intros x(((hp & os & fs & ws & H & A & Max & _) & _) & _);exists hp;auto.
- intros x y hp At E H Keys Words((Tables & Catalog) & Qx).
split;[|exact(QH x y hp At E H Words(conj Tables Catalog)Qx)].
pose proof Tables as(h & os & fs & ws & Ptr & A & Max & _).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Catalog as(C & St).
destruct(catalog_from_older_heap x y hp bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words Cover Tables C)as(T' & C').
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep x y bs tx buf arr msg fence first owns Tables St Dom Byte).
+ intros p P;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact P.
+ exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,x)(proj1 Mx)dispatch_keeps_storage_name _ _ E).
+ intros p P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as <-;exact(Words a L).
- intros x y At Done E Time Origin (((Gx & Qx) & Sx) & Lx).
destruct(classic(simple_root_finish x))as[(Kind & Epi)|Other].
+ assert(Frame:forall ep,evaluate(Qz47d.epilogue_call,x)=(None,ep) ->state_frame ep=state_frame x).
{ intros ep;destruct Epi as[Clean|(w & Snap & Count)];[exact(clean_epilogue_state x ep(path_code _ _ (proj1 M) _ _ At) Clean)|
exact(matched_epilogue_state x ep w(path_code _ _ (proj1 M) _ _ At) Snap Count)]. }
destruct(framed_root_finish_evaluation x y Done Frame Kind E)as(ep & Same & Exit).
split;[|left;exact(root_finish_clears_go ep y Exit)].
assert(Ry:Result y).
{ right;exists ep,y;split;[change(mapped(state_frame ep));rewrite Same;exact(path_mapped _ _ _ _ M At)|].
exact(conj(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x ep Same Lx)(conj Exit eq_refl)). }
split;[|exact Ry]. destruct Gx as(T & C & St).
destruct(reusable_root_finish x y bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns
(path_mapped _ _ _ _ M At) T C Done Frame Kind E)as(T' & C' & Mem).
split;[|exact(QM x y Mem Qx)].
split;[exact T'|split;[exact C'|]].
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Me:mapped ep)by(change(mapped(state_frame ep));rewrite Same;exact(path_mapped _ _ _ _ M At)).
assert(K:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Key;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k) Same:FLOOKUP(globals ep)k=FLOOKUP(globals x)k).
refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) Key _ _ Exit).
apply forallb_forall;intros item _;reflexivity. }
apply(beacon_storage_keep x y bs tx buf arr msg fence first owns T St Dom Byte).
* intros h H;unfold heap_ptr_at;rewrite K by reflexivity;exact H.
* apply K;reflexivity.
* intros h H a _ _;now rewrite Mem.
+ destruct(Finish x y At Done E Time Origin Other Gx Sx Qx Lx)as((Gy & Ry) & Next).
split;[exact(conj Gy Ry)|destruct Next as[Stop|(Sy & Ly)];[now left|right;exact(conj(conj Gy Sy)Ly)]].
- intros x y op At Fetch Open E Time(((Gx & Qx) & Sx) & Lx).
destruct(Dispatch x y op At Fetch Open E Time Gx Sx Qx Lx)as(GQ & Sy & Next).
split;[exact(conj GQ Sy)|].
exact(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first lo Before After x y (path_mapped _ _ _ _ M At) E Lx Next).
- intros x y op At Fetch Priced E Time(((Gx & Qx) & Sx) & Lx).
exact(beacon_reject_live x y bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After (path_mapped _ _ _ _ M At) Fetch E (proj1 Gx) Sx Lx
(fun _ No=>False_rect _ (No Priced))).
Qed.
Definition head_orders {F} msg tx (s:state 64 F):Prop:=
message_warm_order s msg /\transaction_fields_after_record s tx.

Lemma orders_memory {F} msg tx(x y:state 64 F):memory y=memory x ->head_orders msg tx x ->head_orders msg tx y.
Proof.
unfold head_orders,message_warm_order,transaction_fields_after_record,gas_cell;intros E;now rewrite E.
Qed.

Lemma orders_below {F}(x y:state 64 F)bs tx msg fence first owns hp:
heap_ptr_at x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
runtime_tables_owning x bs tx msg fence first owns ->head_orders msg tx x ->head_orders msg tx y.
Proof.
intros Hp Keep(h & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Bound & _)(Warm & Fields).
pose proof(eq_trans(eq_sym Hp)H)as Eq;injection Eq as <-.
pose proof(w2n_lt hp).
split.
- apply(message_warm_order_frame x y msg ltac:(lia));[intros a [_ End];apply Keep;lia|exact Warm].
- apply(transaction_field_floor_frame x y tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1a5b.

Module Qz1a5c.
Import Qzf20.
Import Qz9b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd8c Qzd77 Qzd9f Qz7ca Qz1e3 Qza0 Qz2c4 Qzf Qzd Qz1dd Qz1d0 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcf0 Qzd9f.
Import Qz150d Qz2be Qzd80 Qz1a0 Qz1237.
Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz15cd Qz15af Qzd7d Qz1a5b Qzd78.
Definition early_kept {F} pl bo (x y:state 64 F):Prop:=
forall a,system_early_catalog_cells pl bo a ->memory y a=memory x a.
Definition prepared_early {F}(sys:state 64 F)lower pl bo:Prop:=
forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
early_kept pl bo s t.

Lemma early_below_heap {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
runtime_tables_owning s bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
heap_ptr_at s hp ->forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n hp.
Proof.
intros(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit) Hp a Early.
pose proof(eq_trans(eq_sym Hp)Ptr)as Eq;injection Eq as <-.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (builder buf) tx b len ->w2n b+len<=w2n hp).
{ intros b len H;apply(proj2(proj2(Limit b len (or_introl(or_introl(or_introl H)))))). }
pose proof(C pl 64 ltac:(right;left;auto))as P.
pose proof(C bo 72 ltac:(right;right;right;left;left;right;left;auto))as B.
pose proof(w2n_lt hp).
destruct(early_catalog_field_owned bs pl rows n log bo arr (builder buf) tx a ltac:(lia) ltac:(lia) Early)
as(b & len & R & (_ & End)).
pose proof(C b len R);lia.
Qed.

Theorem beacon_driver_early input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv head last ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached Qz15.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->
early_kept pl bo head last ->prepared_early sys lower pl bo.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Drive Kept ready t child At Ev Call Cut.
destruct(actual_beacon_prepared_driver_words input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child
D Beacon Enter Frame Out Sys U P Time Run Prior Cell At Ev Call Cut)
as(x & y & r & Site & E & Back & (tx & log & buf & dir & floor & msg & fence & first & packet & stop & Tables & Cat) & Words).
assert(x=head)by(exact(unique_system_driver sys x head
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))
(reached_trans _ _ _ _ _ _ At Site) Scope));subst x.
rewrite Drive in E;injection E as _ <-.
pose proof Tables as(hp & _ & _ & _ & Ptr & _ & Top & _).
change(w2n heap_limit)with scratchStart in Top.
intros a H;pose proof(early_below_heap head bs pl rows n bo arr tx log buf msg fence first packet stop hp (seed_owned_runtime_tables head bs tx msg fence first _ Tables) Ptr a H).
change(memory(state_frame t)a=memory ready a);rewrite Back.
exact(eq_trans(Kept a H)(Words a ltac:(lia))).
Qed.
End Qz1a5c.

Module Qz1a5d.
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
Import Qzd Qzf Qz1a0 Qz9b Qz428 Qz2c1 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8a3 Qz258 Qz11.
Import list.
Import Qz8a4 Qz1d0 Qz257 Qz45d Qz248 Qz5d7 Qz5d5 Qz30a Qz30b Qz309 Qz432 Qz306 Qz1ee Qz30f Qz1e2 ProtectedGlobal Qz255 Qz1d1 Qzc7.
Import extra.
Import Parameters.
Import Qz8a5 Qz45c Qz45a Qzed Qzaf Qz45b Qz459 Qz15 Qz11 Qz14 Qz1e2.
Import Qz5f0.
Import Qz1622 Qza0.
Import Qz1623 Qze.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qze Qz171 Qz5cc Qz5d1 Qz432 Qz383 ProtectedGlobal Qz382 Qz51c.
Import Qz2ef Qz1e3 Qz9d0 Qz5d2 Qz79e Qz5d5 Qz464 Qz428 Qz8a3 Qz45f Qz463 Qz311.
Import Qz9d1 Qz111f Qz1120 Qz9f8 Qz45e Qz258.
Import alignment.
Import Qzaff Qz8a5.
Import Qz1624 Qz111f.
Example target_startup_checks:
forallb(excluded_entry fork_target_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry fork_target_mark writer_family)(functions guestAst)=true /\
forallb(entry_ok evm_key_name key_after_init_calls)(functions guestAst)=true /\keeps_key evm_key_name key_after_init_calls after_key_startup=true /\
excludes_site calls_mem_init no_main_calls after_key_startup=true /\check_marks [] after_key_startup=true /\writes_other_heap after_key_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem target_after_evm_startup {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->fork_target_mark p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct target_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ fork_target_mark Obs Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.
Local Lemma target_mark_tail (p q:prog 64):fork_target_mark (Seq p q)=fork_target_mark (Seq p Skip).
Proof. destruct p;reflexivity. Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->fork_target_mark (Seq p Skip)=false ->excludes_site fork_target_mark key_startup_callees p=true ->fork_target_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Off Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[rewrite target_mark_tail,Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 target_startup_checks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>negb(fork_target_mark(Seq a Skip)) && excludes_site fork_target_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->fork_target_mark p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(target_action_before evm_start after_key_startup e u p(proj1 M)eq_refl eq_refl Mark Path)as(t & Run & R).
destruct(target_after_evm_startup e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct target_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[H0 Good];apply andb_true_iff in H0 as[Off No];apply Bool.negb_true_iff in Off.
destruct(target_action_before a(key_spine rest)e u p(proj1 M)Off No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem target_key_buffer {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached Qz15.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(target_action_before first_initializer _ en u p(proj1 M)eq_refl eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(target_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Theorem returned_target_key_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
forall kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\w2n kb+128<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
intros kb InitKey.
destruct(target_key_buffer start u _ M B Chosen Reach)as(kb0 & _ & _ & K0 & _ & base & H0 & Below & _).
rewrite InitKey in K0;injection K0 as <-.
unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|exact Below].
Qed.

Import Qzb11 Qz9d5 Qz9d4 Qz257.
Theorem system_target_key_order {F}(start s:state 64 F) key cell:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction)s ->
List.In key system_target_globals ->FLOOKUP(globals s)key=Some(ValWord cell) ->
forall kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n cell.
Proof.
intros M Base Site K Bind kb Init.
destruct(system_fork_frame start s (proj1 M) Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(returned_target_key_order start u v key ret K M Base At Run kb Init)as(ptr & Ptr & L).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),
(f_equal (@globals 64 F)Frame:globals last=globals v),Ptr in Bind.
injection Bind as <-;exact L.
Qed.
End Qz1a5d.

Module Qz1a5e.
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
Import list.
Import extra.
Import Parameters.
Import Qzed Qz5d7 Qz45b Qzd Qz257 Qz45f Qz1622 Qz248 Qz342 Qz26 Qz5d5 Qz9af Qz1624 Qz9b0 Qz459 Qz11 Qz428 Qz462 Qz1e Qz2ef Qz1dd Qz30f Qz1d0 Qz9c8 Qz432 Qz7ad Qz34e Qz1e3 Qz1623 Qz8a5 Qzf Qz15 Qz45c Qz9f7 Qz9c9 Qz1a0 Qz1e2 Qzc7 Qzaf Qz130c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition decoder_call_mark(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "decode_host_input")
|_=>false end.
Example input_key_marks:
forallb(excluded_entry decoder_call_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry decoder_call_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_key_before_input {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->decoder_call_mark p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ decoder_call_mark (proj2 input_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma input_key_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->excludes_site decoder_call_mark key_startup_callees p=true ->decoder_call_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 input_key_marks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma input_key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site decoder_call_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->decoder_call_mark p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(input_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_before_input e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(input_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem input_call_evm_key {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decoder_call_mark p=true ->reached Qz15.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(input_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(input_key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qz1a5e.

Module Qz1a5f.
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
Import Qzcad Qz2c1 Qz63d Qz1a5e Qz19a8 Qzc9a Qzcf0 Qz2c0 Qz2be Qz208 Qz12c Qzd Qz257 Qzb Qz9bb Qzc08 Qzc0f Qz50f Qz45f Qz1622 Qz45e Qz96 Qz26 Qz1064 Qz30c Qz9af Qz184a Qzc0e Qzbeb Qz1843 Qzc7e Qz1624 Qz9b0 Qz459 Qz65c Qz65f Qzbf0 Qz8a6 Qzbf5 Qz428 Qz351 Qz509 Qz14 Qzbed Qzbec Qz1e Qz2ef Qz7ca Qz3b0 Qz19a7 Qz22 Qz1dd Qzd55 Qz661 Qz1d0 Qz432 Qzd43 Qz8a5 Qzf Qzc3b Qzc10 Qzd45 Qzc3c Qzc31 Qzc32 Qzc3d Qzd44 Qz15 Qz1a0 Qz675 Qzc9b Qzc7 Qzcaa Qzaf Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition installed_key_before {F}(start:state 64 F)(si:word 64):=
forall kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,installed_key_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz45f.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ intros kb Kb;destruct(input_call_evm_key start d input_call M Base eq_refl At)as(k0 & _ & _ & K & _ & lim & Hlim & Fits).
rewrite Kb in K;injection K as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.

Local Lemma initialized_setup_key_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz15.entry_call start initialized_attempt_tail u ->
exists si pl (fin bs:word 64),installed_key_before start si /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\allocated_through(w2n fin)(globals u) /\allocated_withdrawal_slice(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz15.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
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
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(withdrawal_slice_transfer (memory b)(memory u)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.

Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached Qz15.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached Qz15.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_key_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start validation_site s ->has_word s(strlit "si")si ->installed_key_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start execute_suffix t ->has_word t(strlit "si")si ->installed_key_before start si.
Proof.
intros D start Root S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=guest_table)by exact(path_code _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

unfold has_word in S;rewrite SiT in S.
destruct(recover_route _ _ _ _ _ _ (proj1 count_validation_path) C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(validation_call,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(validation_input_key_order input ctxt s0 k v si D At S).
Qed.
Theorem output_payload_after_key input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\installed_key_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _).
destruct(ProofBatch0075.Qz184a.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
split;[lia|].
intros ws H;specialize(Digit ws H);lia.
Qed.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_payload_key input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\installed_key_before start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(output_payload_after_key input ctxt s0 k lower out pl D U P Visit).
- pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia.
- unfold has_word in *;rewrite <-Keep;exact Pl.
Qed.
End Qz1a5f.

Module Qz1a60.
Import Qzd Qz1e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz1a0 Qz1d0 Qza0 Qzf Qz15 Qz1e Qz26 Qz257.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qz9d5 Qzb11 Qz9d1 Qz9ab Qz1622 Qz1624 Qz1623 Qz1143 Qz7a5 Qz8a6 Qz7a6 Qz130d Qz1715 Qz1717 Qz1a5d Qz1a5f Qzd44 Qz45f.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition driver_workspace_order {F}(head:state 64 F)(a:word 64):=
(forall ws,FLOOKUP(globals head)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall kb,FLOOKUP(globals head)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n a).

Local Definition fresh_marker(p:prog 64):=match p with
| panLang.Call _ f _=>bool_decide(f=strlit "state_fresh_tx")
| _=>false end.
Local Example fresh_observed:digit_observer_checked fresh_marker=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_workspace_order input ctxt s0 k sys p head a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->reached body sys p head ->
(driver_workspace_order head a <->digit_workspace_before start a /\installed_key_before start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base guestAst _ s0 D)as Base.
assert(Fresh:reached Qz15.entry_call start Qz9ab.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz9ab.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & _ & _ & Init & Ksys & _).
destruct(reached_digit_workspace start sys fresh_marker Qz9ab.fresh_tx_call M Base (declared_workspace_zero _ _ D) fresh_observed eq_refl Fresh)
as(ws & Hp & Wsys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
assert(Key:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C Keep Path));exact Ksys. }
assert(Work:FLOOKUP(globals head)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C
(eq_refl:keeps_key workspace_key post_workspace_function body=true)Path));exact Wsys. }
split;intros (W & K);split;intros x X.
- unfold heap_ptr_at in Hp,X;rewrite Hp in X;injection X as <-;exact(W _ Work).
- rewrite Init in X;injection X as <-;exact(K _ Key).
- rewrite Work in X;injection X as <-;exact(W _ Hp).
- rewrite Key in X;injection X as <-;exact(K _ Init).
Qed.

Theorem installed_target_workspaces input ctxt s0 k sys p head key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->reached body sys p head ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
driver_workspace_order head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base guestAst _ s0 D)as Base.
apply(proj2(system_workspace_order input ctxt s0 k sys p head cell D Site Path)).
split;[|exact(system_target_key_order start sys key cell M Base Site K Bind)].
destruct(system_fork_frame start sys (proj1 M) Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(returned_fork_target_digit_order start u v key ret K M Base (declared_workspace_zero _ _ D) At Run)as(ptr & Ptr & L).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),
(f_equal (@globals 64 _)Frame:globals last=globals v),Ptr in Bind.
injection Bind as <-;exact L.
Qed.
End Qz1a60.

Module Qz1a61.
Import Qz1a60.
Import Qz819.
Import Qzf20.
Import Qz9b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd8c Qzd77 Qzd9f Qz7ca Qz1e3 Qza0 Qz2c4 Qzf Qzd Qz1dd Qz1d0 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcf0 Qzd9f.
Import Qz150d Qz2be Qzd80 Qz1a0 Qz1237.
Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz15cd Qz15af Qzd7d Qz1a5b Qzd78.
Import Qz9f8 Qz45e Qz1a5c.

(* A later system call can read a different operand from the one at
   the current driver's entry. Its word is in the owned prefix of the
   block state, outside both scratch areas and below the payload. *)
Definition driver_input_word {F}(head:state 64 F) (bs pl bo a:word 64):Prop:=
system_early_catalog_cells pl bo a \/
(w2n a+16<=w2n pl /\w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\
driver_workspace_order head a /\
forall nib,FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma driver_input_owned {F}(head:state 64 F) bs pl rows n log bo arr region tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->driver_input_word head bs pl bo a ->
exists b len,withdrawal_block_regions bs pl rows n log bo arr region tx b len /\contained_word b len a.
Proof.
intros P B [E|(_ & End & Low & _)].
- exact(early_catalog_field_owned bs pl rows n log bo arr region tx a P B E).
- exists (n2w 88:word 64),(w2n bs+80-88);split.
+ right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.

Lemma driver_input_heap {F}(head s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
runtime_tables_owning s bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
heap_ptr_at s hp ->forall a,driver_input_word head bs pl bo a ->w2n a+8<=w2n hp.
Proof.
intros Group H a [E|[L _]].
- exact(early_below_heap s bs pl rows n bo arr tx log buf msg fence first packet stop hp Group H a E).
- destruct Group as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
pose proof(proj2(proj2(Limit pl 64 ltac:(left;left;left;right;left;auto))))as P;lia.
Qed.
End Qz1a61.

Module Qz1a62.
Import Qzf20.
Import Qz9b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qzd8c Qzd77 Qzd9f Qz7ca Qz1e3 Qza0 Qz2c4 Qzf Qzd Qz1dd Qz1d0 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcf0 Qzd9f.
Import Qz150d Qz2be Qzd80 Qz1a0 Qz1237.
Local Abbreviation builder:=Qzd77.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz15cd Qz15af Qzd7d Qz1a5b Qzd78.
Import Qz1a5c Qz1a61.

Definition driver_orders {F} bs pl bo msg tx (head s:state 64 F):Prop:=
head_orders msg tx s /\
forall a,driver_input_word head bs pl bo a -> memory s a=memory head a.




Lemma driver_orders_memory {F} bs pl bo msg tx (head x y:state 64 F):
memory y=memory x ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros E (Q & K);split;[exact(orders_memory msg tx x y E Q)|].
intros a H;rewrite E;exact(K a H).
Qed.
Lemma driver_orders_low {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
heap_ptr_at x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
runtime_tables_owning x bs tx msg fence first owns ->
driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros owns Hp Keep G (Q & K);split;[exact(orders_below x y bs tx msg fence first owns hp Hp Keep G Q)|].
intros a H;exact(eq_trans(Keep a (driver_input_heap head x bs pl rows n bo arr tx log buf msg fence first packet stop hp G Hp a H))(K a H)).
Qed.
End Qz1a62.

Module Qz1a63.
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
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz257.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qze03 Qzf20 Qze2a.
Theorem reserved_message_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret (owns:word 64->N->Prop):
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Cover (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot M T Run Post.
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
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
pose proof(runtime_delete_writes s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M) Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _) Width eq_refl Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(runtime_mutated_member s t hp owns pre r post Group Unique Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxR:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M) Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t (strlit "bs") ret ltac:(cbn;auto)(proj1 M) Run);exact Bs|split;[rewrite(delete_global_read s t (strlit "ts") ret ltac:(cbn;auto)(proj1 M) Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.

Theorem reserved_linked_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret (owns:word 64->N->Prop):
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
linked_or_empty s r) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Cover Group Member Slot M T Run Links.
apply(reserved_message_delete s t bs pl rows n bo arr tx log builder msg fence first o row tab ret owns Cover Group Member Slot M T Run).
intros Ok hp r Ptr Binding Ready.
pose proof Binding as((_ & Field) & _);rewrite Slot in Field;injection Field as Addr.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
exact(proj1(linked_member_delete s t hp r ret Ready(Links Ok hp r Ptr Binding Ready)(proj1 M)Arg Run)).
Qed.
End Qz1a63.

Module Qz1a64.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz14ff Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qz14d4 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qzd7b Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Local Opaque evaluate guest_table.
Theorem mutable_delete_keeps_fresh {F}(s t:state 64 F)hp tx old fresh owns r spec ret:
reusable_instance_group s hp owns(old++fresh) ->List.NoDup(map table_address(old++fresh)) ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.In r fresh ->List.In spec tx_rows ->
represents_block_row s tx spec r ->~List.In(record_offset spec)[8;24;40;56] ->
(forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address q)) ->instance_ready s hp q) ->
owns tx 72 ->w2n tx+72<=dimword 64 ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell t tx i=Word(table_address q)) ->instance_ready t hp q.
Proof.
intros Group ND Bind In Spec Binding Mutable Strong Own Fit C Arg Run q Q Case.
assert(R:List.In r(old++fresh))by(apply in_or_app;now right).
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(runtime_delete_writes s t r hp ret Ready C Arg Run)as Writes.
assert(Keep:forall i,List.In i [8;24;40;56] ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply Writes;apply(apart_cell r tx 72).
- intros b len d size [-> ->] Reg;exact(Apart tx 72 d size Own Reg).
- destruct I as[<-|[<-|[<-|[<-|[]]]]];unfold contained_word;rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
assert(Pre:List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address q)).
{ destruct Case as[I|(i & I & Slot)];[now left|right;exists i;rewrite <-Keep by exact I;auto]. }
rewrite map_app in ND.
assert(Ne:table_address r<>table_address q).
{ intros Eq;destruct Pre as[I|(i & I & Slot)].
- apply(NoDup_app_disj (map table_address old)(map table_address fresh)ND(table_address q));[now apply in_map|rewrite <-Eq;now apply in_map].
- pose proof(NoDup_app_remove_l _ _ ND)as Fnd.
rewrite <-(bound_row_addresses s tx tx_rows fresh Bind)in Fnd.
pose proof Binding as((_ & At) & _).
assert(L:List.In i(map record_offset tx_rows))by(destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;tauto).
assert(E:record_offset spec=i).
{ apply(distinct_mapped_members (record_pointer s tx)(map record_offset tx_rows)_ _ Fnd (in_map _ _ _ Spec)L).
unfold record_pointer;now rewrite At,Slot. }
apply Mutable;now rewrite E. }
destruct(Strong q Q Pre)as(Base & Width & Wide & Live).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(table_contents_frame s t hp hp _ _ _ (table_lanes q)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Reg Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros d sz p m [-> ->] Seg;exact(proj2 Group r q R Q Ne b n p m Reg Seg).
Qed.
End Qz1a64.

Module Qz1a65.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzb Qz14fe Qz14fd Qze03 Qze00 Qzd81 Qz13fc Qz1507 Qz14d4 Qz1566 Qz1457 Qza0c Qz1a0 Qz819 Qza12 Qzc42 Qz1e Qzf Qzd Qz1dd Qz1d0 ProtectedGlobal Qz257.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Example delete_catalog_keys_checked:
forallb delete_keeps [strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem deleted_member_keeps_directory {F}(s t:state 64 F)hp dir segments records zones r index bs tx members ceiling ret:
mapped s ->catalog_directory s hp dir segments records zones ->
catalog_reads_before s hp dir segments records zones ceiling ->
catalog_separates_table segments records zones r ->List.In r members ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->apart_from(builder_protected_segments bs tx members)index ->
reusable_instance_ready s hp r ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
catalog_directory t hp dir segments records zones /\instance_ready t hp index /\
FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)) /\
catalog_reads_before t hp dir segments records zones ceiling.
Proof.
intros M Dir Reads Sep Member Name Ready Protect Live Arg Run.
pose proof(runtime_delete_writes s t r hp ret Live(proj1 M)Arg Run)as Writes.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof delete_catalog_keys_checked as K;rewrite forallb_forall in K;specialize(K k I).
apply Bool.andb_true_iff in K as(Closed & Body);exact(run_keeps_key _ _ Closed (_,s)(proj1 M)Body _ _ Run). }
pose proof Dir as(P & N & Floor & Bounds & Table & Cat).
assert(Ptr:heap_ptr_at t hp).
{ unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M)Run);exact P. }
assert(Keep:forall p n,directory_read_piece s hp dir segments records zones p n ->forall a,contained_word p n a ->memory t a=memory s a).
{ intros p n Piece a [Lo Hi];apply Writes;intros(b & len & Seg & L & U).
destruct(Sep b len Seg)as(Cov & Ra & Za).
pose proof(catalog_pieces_apart s hp dir segments records zones b len Cat Cov Ra Za p n Piece);unfold segment_apart in *;lia. }
assert(Ix:instance_ready t hp index).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes index)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros p n a Piece [Lo Hi];apply Writes;intros(b & len & Seg & Lw & Up).
assert(B:builder_protected_segments bs tx members b len)by(right;right;exists r;auto).
pose proof(Protect b len p n B Piece);unfold segment_apart in *;lia. }
assert(K:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;right;now left).
split.
- exact(catalog_directory_piece_frame s t hp hp dir segments segments records zones Dir M Dom Byte Ptr(N.le_refl _)(or_introl eq_refl)(Keys _(or_introl eq_refl))Keep).
- split;[exact Ix|split;[now rewrite K|]].
exact(catalog_reads_before_frame s t hp hp dir segments segments records zones ceiling index Dir Reads Keep Name K Ready Ix).
Qed.
End Qz1a65.

Module Qz1a66.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz76a Qz769.
Import Qz76b.
Import Qz76c.
Import Qz772.
Import Qzd8e Qz76f.
Import Qz768.
Import Qz531 Qz1a0 Qzd8f.
Import Qzd90 Qz537 Qz198 Qz96.
Import Qzd91 Qzd92 Qz3c6.
Import Qzd93.
Import Qz76d Qz770 Qzd95 Qzd94.
Import Qzd96 Qzdff Qzd81 Qza0f Qza0c Qza12 Qz819 Qz81e Qz7e7 Qz515 Qz1c0 Qz12c Qz192.
Import Qz80b Qz81d Qz559 Qz591 Qz545 Qz587.
Import alignment.
Import Qz582 Qze20 Qze22 Qze23 Qzdbe Qza0d Qzdba Qzdb4 Qzdad Qzdb0 Qz592 Qza0e Qz1b6 Qz19f.
Import Qze1f Qze24 Qze26.
Import Qz758 Qze27 Qze28 Qze29 Qza10.
Import Qze2a Qzd8d Qze31 Qz1aa Qz1a8 Qz192.
Import Qze32 Qz1252 Qze00 Qze01 Qz343 Qz1019 Qz191.

(* Truncating a tracked reusable row (the access rollback of AA/AK) writes only inside that row's own
   cells and keeps it ready and linked; the group, its peers and every owner region are framed. *)




Lemma truncate_ordinary:ordinary_or_raise truncate_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma truncate_loop_inv {F}(P:state 64 F->Prop):
(forall x u,P x ->evaluate(truncate_body,dec_clock x)=(None,u) ->P u) ->
forall s t,P s ->evaluate(truncate_loop,s)=(None,t) ->P t.
Proof.
intros Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Ps E;change(evaluate(While truncate_guard truncate_body,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s truncate_guard) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[|injection E as <-;exact Ps];destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(truncate_body,dec_clock s)) as [[o|] u] eqn:B.
- pose proof(ordinary_or_raise_sound truncate_body truncate_ordinary _ _ _ B) as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ B) as Used;cbn [dec_clock set_clock clock] in Used;exact(IH(clock u) ltac:(lia) u eq_refl t(Step s u Ps B)E).
Qed.

Theorem truncate_member_writes {F}(s t:state 64 F)hp r ret:
mapped s ->has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r /\writes_within(instance_cell r)(memory s)(memory t) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Row Run.
assert(Sh:exists sh e q,function_body guestFn_htab_truncate=Dec(strlit "stride")sh e(Seq truncate_loop(panLang.Return q)))by(do 3 eexists;reflexivity).
destruct Sh as(sh & e & q & Sh);rewrite Sh in Run.
destruct(dec_peel _ _ _ _ _ _ _ Run ltac:(discriminate))as(val & u & _ & _ & Body & ->).
set(s1:=set_var(strlit "stride")val s)in Body.
destruct(seq_some _ _ _ _ _ Body)as[Loop|(m & Loop & Ret)].
{ exfalso;change(evaluate(While truncate_guard truncate_body,s1)=(Some(panSem.Return ret),u))in Loop.
exact(ordinary_while _ _(ordinary_or_raise_sound truncate_body truncate_ordinary)_ _ _ Loop). }
pose(P:=fun y:state 64 F=>mapped y /\has_word y(strlit "t")(table_address r) /\truncate_row y hp r /\
writes_within(instance_cell r)(memory s)(memory y) /\memaddrs y=memaddrs s /\be y=be s).
assert(P1:P s1).
{ refine(conj M(conj _(conj(truncate_row_data s s1 hp r eq_refl eq_refl eq_refl Row)(conj(fun a _=>eq_refl)(conj eq_refl eq_refl))))).
unfold s1,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact T. }
assert(Step:forall y z,P y ->evaluate(truncate_body,dec_clock y)=(None,z) ->P z).
{ intros y z(My & Ty & Ry & Wy & Dy & By) B.
assert(Rd:truncate_row(dec_clock y)hp r)by(apply(truncate_row_frame y _ hp r);[unfold state_frame,dec_clock;destruct y;reflexivity|exact Ry]).
destruct(truncate_body_row(dec_clock y)z hp r My Ty Rd B)as(Loc & Rz).
destruct(actual_truncate_deletion(dec_clock y)z(proj1 My)B)as(_ & ret' & (args & ls & sh' & en & last & Lookup & At & Vars & Del & End & Tab) & _).
destruct(truncate_row_frame _ en hp r At Rd)as(Ready & _).
assert(Code:code en=guest_table)by(rewrite(f_equal (@code 64 F)At:code en=code(dec_clock y));exact(proj1 My)).
pose proof(runtime_delete_writes en last r hp ret' Ready Code(Tab _ Ty)Del)as Wd.
destruct(evaluate_invariants _ _ _ _ B)as(Dz & _ & Bz & _).
split;[exact(mapped_preserved _ _ _ _ B My)|split;[unfold has_word;rewrite Loc;exact Ty|split;[exact Rz|split]]].
- intros a Na;rewrite(f_equal (@memory 64 F)End:memory z=memory last),(Wd a Na).
rewrite(f_equal (@memory 64 F)At:memory en=memory(dec_clock y));exact(Wy a Na).
- split;[rewrite Dz;exact Dy|rewrite Bz;exact By]. }
pose proof(truncate_loop_inv P Step s1 m P1 Loop)as(_ & _ & Rm & Wm & Dm & Bm).
destruct(return_mem _ _ _ _ Ret)as(Mu & _).
destruct(evaluate_invariants _ _ _ _ Ret)as(Du & _ & Bu & _).
split;[|split;[|split]].
- apply(truncate_row_data m _ hp r);[exact Mu|exact Du|exact Bu|exact Rm].
- intros a Na;change(memory u a=memory s a);rewrite Mu;exact(Wm a Na).
- change(memaddrs u=memaddrs s);rewrite Du;exact Dm.
- change(be u=be s);rewrite Bu;exact Bm.
Qed.

(* The reusable group survives truncating one of its members: owners (packet and builder regions
   included) and peers are untouched, and the truncated row stays ready and linked. *)
Theorem truncate_group_member {F}(s t:state 64 F)hp owns prefix r suffix ret:
let members:=prefix++r::suffix in
mapped s ->has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
reusable_instance_group t hp owns members /\truncate_row t hp r /\memaddrs t=memaddrs s /\be t=be s /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members M T Row Group Unique Run.
destruct(truncate_member_writes s t hp r ret M T Row Run)as(Rt & W & D & B).
pose proof Rt as((_ & _ & _ & Rep) & _).
destruct(runtime_mutated_member s t hp owns prefix r suffix Group Unique D B W Rep)as(G & Keep).
exact(conj G(conj Rt(conj D(conj B Keep)))).
Qed.
End Qz1a66.

Module Qz1a67.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz76a Qz769.
Import Qz76b.
Import Qz76c.
Import Qz772.
Import Qzd8e Qz76f.
Import Qz768.
Import Qz531 Qz1a0 Qzd8f.
Import Qzd90 Qz537 Qz198 Qz96.
Import Qzd91 Qzd92 Qz3c6.
Import Qzd93.
Import Qz76d Qz770 Qzd95 Qzd94.
Import Qzd96 Qzdff Qzd81 Qza0f Qza0c Qza12 Qz819 Qz81e Qz7e7 Qz515 Qz1c0 Qz12c Qz192.
Import Qz80b Qz81d Qz559 Qz591 Qz545 Qz587.
Import alignment.
Import Qz582 Qze20 Qze22 Qze23 Qzdbe Qza0d Qzdba Qzdb4 Qzdad Qzdb0 Qz592 Qza0e Qz1b6 Qz19f.
Import Qze1f Qze24 Qze26.
Import Qz758 Qze27 Qze28 Qze29 Qza10.
Import Qze2a Qzd8d Qze31 Qz1aa Qz1a8 Qz192.
Import Qz1a66 Qze32 Qze6a Qz1982 Qz191 Qzc7 Qz15cf Qz1252 Qze00 Qz12c Qz12a Qzb Qz257 Qz174a Qzed2 Qz1507 Qz1457.

(* rollback_child_access on the shared warm rows: the two truncates (AA at child+168, AK at child+176)
   act on members of the reusable group; each row's ready/linked evidence is carried across the other
   row's truncate by row disjointness, and the group, owners and listed globals are framed. *)

Lemma trunc_call_run {F}(s u:state 64 F) child ti ni tab:
code s=guest_table ->has_word s(strlit "child")child ->gas_cell s child ti=panSem.Word tab ->
evaluate(trunc_call ti ni,s)=(None,u) ->
exists en z v,has_word en(strlit "t")tab /\state_frame en=state_frame s /\
evaluate(function_body guestFn_htab_truncate,en)=(Some(panSem.Return v),z) /\u=set_locals(locals s)z.
Proof.
intros C Child T E.
unfold trunc_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A in E;try discriminate E.
cbn [extra.OPT_MMAP] in A.
destruct (eval s (child_gas_load ti)) as [table_value|] eqn:Tv in A;try discriminate A.
destruct (eval s (child_gas_load ni)) as [saved_value|] eqn:Nv in A;try discriminate A;injection A as <-.
assert (Ev:table_value=ValWord tab).
{ change (eval s (panLang.Load One (Qzb.increment (strlit "child") (n2w ti)))=Some table_value) in Tv;cbn [eval] in Tv;rewrite (increment_eval s _ _ (n2w ti) Child) in Tv.
cbn [ValWord is_wf_shape mem_load mem_load_f] in Tv;destruct (classical_dec _) in Tv;try discriminate Tv.
unfold gas_cell in T;rewrite T in Tv;injection Tv as <-;reflexivity. }
subst table_value.
assert (Fn:FLOOKUP guest_table (strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(function_body guestFn_htab_truncate,One))) by (vm_compute;reflexivity).
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct (clock s=?0) eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context [evaluate(_,?st)]=>set (entry:=st) in E end.
lazymatch type of E with context [evaluate(?p,entry)]=>destruct (evaluate(p,entry)) as [[r|] z] eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct (negb _) in E;try discriminate E;injection E as <-.
exists entry,z,v;split;[reflexivity|split;[reflexivity|split;[exact B|reflexivity]]].
Qed.

Theorem rollback_access_runtime {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->has_word e(strlit "child")child ->
reusable_instance_group e hp owns members ->List.NoDup(map table_address members) ->
List.In rA members ->List.In rK members ->table_address rA<>table_address rK ->
truncate_row e hp rA ->truncate_row e hp rK ->
gas_cell e child 168=panSem.Word(table_address rA) ->gas_cell e child 176=panSem.Word(table_address rK) ->
~instance_cell rA(child+n2w 176)%w ->
evaluate(function_body guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
reusable_instance_group t hp owns members /\truncate_row t hp rA /\truncate_row t hp rK /\
memaddrs t=memaddrs e /\be t=be e /\
(forall b n a,owns b n ->contained_word b n a ->memory t a=memory e a) /\
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
Proof.
intros M Ch G U IA IK Ne RA RK SA SK Keep176 Run.
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))access_keys k In)as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qz257.run_keeps_key k access_allow Closed(_,e)(proj1 M)Checked _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
pose proof(proj2 G rK rA IK IA(fun E=>Ne(eq_sym E)))as ApKA.
rewrite child_access_shape in Run.
destruct(seq_some _ _ _ _ _ Run)as[R1|(u & R1 & R2)].
{ destruct(ordinary_call_exit _ _ _ _ _ R1 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run e u child 168 264 _(proj1 M)Ch SA R1)as(en1 & z1 & v1 & T1 & Fr1 & Run1 & ->).
assert(M1:mapped en1)by(change(mapped(state_frame en1));rewrite Fr1;exact M).
assert(RA1:truncate_row en1 hp rA)by exact(truncate_row_frame e en1 hp rA Fr1 RA).
assert(RK1:truncate_row en1 hp rK)by exact(truncate_row_frame e en1 hp rK Fr1 RK).
assert(G1:reusable_instance_group en1 hp owns members)by exact(reusable_rows_same_frame e en1 hp owns members Fr1 G).
destruct(truncate_member_writes en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_ & W1 & _ & _).
destruct(in_split _ _ IA)as(pa & sa & EA).
rewrite EA in G1,U.
destruct(truncate_group_member en1 z1 hp owns pa rA sa v1 M1 T1 RA1 G1 U Run1)as(Gz1 & RAz & Dz1 & Bz1 & Kz1).
rewrite <-EA in Gz1,U.
pose proof(truncate_row_apart en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in *.
assert(Cu:code u=guest_table)by(change(code z1=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(state_frame en1)=guest_table);rewrite Fr1;exact(proj1 M)).
assert(SKu:gas_cell u child 176=panSem.Word(table_address rK)).
{ unfold gas_cell in *;change(memory z1(child+n2w 176)%w=panSem.Word(table_address rK)).
rewrite(W1 _ Keep176);change(memory(state_frame en1)(child+n2w 176)%w=panSem.Word(table_address rK));rewrite Fr1;exact SK. }
destruct(seq_some _ _ _ _ _ R2)as[R3|(w & R3 & R4)].
{ destruct(ordinary_call_exit _ _ _ _ _ R3 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run u w child 176 272 _ Cu Ch SKu R3)as(en2 & z2 & v2 & T2 & Fr2 & Run2 & ->).
assert(M2:mapped en2)by(change(mapped(state_frame en2));rewrite Fr2;exact(mapped_preserved _ _ _ _ Run1 M1)).
assert(Fu:state_frame u=state_frame z1)by reflexivity.
assert(RK2:truncate_row en2 hp rK)by exact(truncate_row_frame u en2 hp rK Fr2(truncate_row_frame z1 u hp rK Fu RKz)).
assert(RA2:truncate_row en2 hp rA)by exact(truncate_row_frame u en2 hp rA Fr2(truncate_row_frame z1 u hp rA Fu RAz)).
assert(G2:reusable_instance_group en2 hp owns members)by exact(reusable_rows_same_frame u en2 hp owns members Fr2(reusable_rows_same_frame z1 u hp owns members Fu Gz1)).
destruct(truncate_member_writes en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_ & W2 & _ & _).
destruct(in_split _ _ IK)as(pk & sk & EK).
rewrite EK in G2,U.
destruct(truncate_group_member en2 z2 hp owns pk rK sk v2 M2 T2 RK2 G2 U Run2)as(Gz2 & RKz2 & Dz2 & Bz2 & Kz2).
rewrite <-EK in Gz2,U.
pose proof(truncate_row_apart en2 z2 hp rK rA RA2 ApKA Dz2 Bz2 W2)as RAz2.
set(w:=set_locals(locals u)z2)in *.
assert(Ft:state_frame t=state_frame w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _ <-;reflexivity. }
assert(Fw:state_frame w=state_frame z2)by reflexivity.
rewrite Fw in Ft.
split;[exact(reusable_rows_same_frame z2 t hp owns members Ft Gz2)|].
split;[exact(truncate_row_frame z2 t hp rA Ft RAz2)|].
split;[exact(truncate_row_frame z2 t hp rK Ft RKz2)|].
split;[exact Dom|split;[exact Byt|split;[|exact Keys]]].
intros b n a O C.
rewrite(f_equal (@memory 64 F)Ft:memory t=memory z2),(Kz2 b n a O C).
change(memory(state_frame en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(Kz1 b n a O C).
change(memory(state_frame en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.

(* The same rollback threads the catalog pieces (directory, read bounds, builder index) through both
   truncates, with the same directory and index witnesses for AA and AK. *)



(* The returning rollback writes only inside the AA and AK cells. *)
Theorem rollback_access_writes {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->has_word e(strlit "child")child ->
reusable_instance_group e hp owns members ->
List.In rA members ->List.In rK members ->table_address rA<>table_address rK ->
truncate_row e hp rA ->truncate_row e hp rK ->
gas_cell e child 168=panSem.Word(table_address rA) ->gas_cell e child 176=panSem.Word(table_address rK) ->
~instance_cell rA(child+n2w 176)%w ->
evaluate(function_body guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
writes_within(fun a=>instance_cell rA a \/instance_cell rK a)(memory e)(memory t).
Proof.
intros M Ch G IA IK Ne RA RK SA SK Keep176 Run.
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
rewrite child_access_shape in Run.
destruct(seq_some _ _ _ _ _ Run)as[R1|(u & R1 & R2)].
{ destruct(ordinary_call_exit _ _ _ _ _ R1 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run e u child 168 264 _(proj1 M)Ch SA R1)as(en1 & z1 & v1 & T1 & Fr1 & Run1 & ->).
assert(M1:mapped en1)by(change(mapped(state_frame en1));rewrite Fr1;exact M).
assert(RA1:truncate_row en1 hp rA)by exact(truncate_row_frame e en1 hp rA Fr1 RA).
assert(RK1:truncate_row en1 hp rK)by exact(truncate_row_frame e en1 hp rK Fr1 RK).
destruct(truncate_member_writes en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_ & W1 & Dz1 & Bz1).
pose proof(truncate_row_apart en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in *.
assert(Fu:state_frame u=state_frame z1)by reflexivity.
assert(Cu:code u=guest_table)by(change(code z1=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(state_frame en1)=guest_table);rewrite Fr1;exact(proj1 M)).
assert(SKu:gas_cell u child 176=panSem.Word(table_address rK)).
{ unfold gas_cell in *;change(memory z1(child+n2w 176)%w=panSem.Word(table_address rK)).
rewrite(W1 _ Keep176);change(memory(state_frame en1)(child+n2w 176)%w=panSem.Word(table_address rK));rewrite Fr1;exact SK. }
destruct(seq_some _ _ _ _ _ R2)as[R3|(w & R3 & R4)].
{ destruct(ordinary_call_exit _ _ _ _ _ R3 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run u w child 176 272 _ Cu Ch SKu R3)as(en2 & z2 & v2 & T2 & Fr2 & Run2 & ->).
assert(M2:mapped en2)by(change(mapped(state_frame en2));rewrite Fr2;exact(mapped_preserved _ _ _ _ Run1 M1)).
assert(RK2:truncate_row en2 hp rK)by exact(truncate_row_frame u en2 hp rK Fr2(truncate_row_frame z1 u hp rK Fu RKz)).
destruct(truncate_member_writes en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_ & W2 & _ & _).
set(w:=set_locals(locals u)z2)in *.
assert(Ft:state_frame t=state_frame w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _ <-;reflexivity. }
intros a Na.
rewrite(f_equal (@memory 64 F)Ft:memory t=memory z2),(W2 a(fun X=>Na(or_intror X))).
change(memory(state_frame en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(W1 a(fun X=>Na(or_introl X))).
change(memory(state_frame en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
End Qz1a67.

Module Qz1a68.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qzf Qzd Qzf20 Qzd8d Qz196f Qz196e Qzc45 Qzd80 Qz89e Qz84d Qz1700 Qz96 Qz1bd Qz12c Qzd81 Qza12 Qza0c Qz848 Qz819 Qz1a0 Qz9b Qz81e Qz1607.
Open Scope N_scope.
Local Opaque evaluate.

(* Runtime-table ownership depends only on heap memory (below the heap pointer, hence below scratchStart), memaddrs,
   byte order and the heap_ptr/bs/ts globals. So it is kept by every step that frames memory below scratchStart and those
   globals -- in particular by every opcode dispatch that passes the reflected stack-effect check
   (RegisteredOpcodeCall.checked_opcode_call_frame). *)
Lemma ready_segments_below {F}(s:state 64 F)hp r c k:reusable_instance_ready s hp r ->instance_segments r c k ->w2n c+k<=w2n hp.
Proof.
intros(_ & _ & Wide & (_ & _ & _ & _ & End & pos & next & live & slots & Lay & _)) Seg.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qza12.table_stride in *;lia.
Qed.

Lemma group_heap_frame {F}(s t:state 64 F)hp owns rows:
reusable_instance_group s hp owns rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->reusable_instance_group t hp owns rows.
Proof.
intros[All Peers]Dom Be Keep;split;[|exact Peers].
intros r I;destruct(All r I)as(Ready & Apart);split;[|exact Apart].
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Be).
intros b n a Seg(Lo & Hi);apply Keep;pose proof(ready_segments_below s hp r b n Ready Seg);lia.
Qed.

Lemma rows_heap_frame {F}(s t:state 64 F)(base:word 64) rows items(bound:N):
(forall row,List.In row rows ->record_offset row+8<=bound) ->w2n base+bound<=dimword 64 ->
memaddrs t=memaddrs s ->(forall a,w2n base<=w2n a ->w2n a+8<=w2n base+bound ->memory t a=memory s a) ->
List.Forall2(represents_block_row s base)rows items ->List.Forall2(represents_block_row t base)rows items.
Proof.
intros Off Room Dom Keep R;induction R as[|row item rs its((D & V) & Sz & St) Rest IH];constructor.
- split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact V| |]]|exact(conj Sz St)].
+ rewrite frame_slot_offset by(pose proof(Off row(or_introl eq_refl));lia);lia.
+ rewrite frame_slot_offset by(pose proof(Off row(or_introl eq_refl));lia);pose proof(Off row(or_introl eq_refl));lia.
- apply IH;intros r In;exact(Off r(or_intror In)).
Qed.

Theorem runtime_tables_heap_frame {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(hp & old & fresh & warm & Hp & Al & Lim & O1 & O2 & O3 & O4 & O5 & Bs & Ts & Rb & Rt & Rm & G & Nd & Own) Dom Be Keys Keep.
assert(SS:w2n heap_limit=scratchStart)by(rewrite limit_val,scratch_val;reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp) as Hd.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(group_heap_frame s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(rows_heap_frame s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.




(* The weaker frame sufficient for runtime-table ownership: only the memory below the entry heap pointer must be kept
   (temporary allocations above it, released before the step ends, are allowed), together with the registered globals. *)
End Qz1a68.

Module Qz1a69.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz76a Qz769.
Import Qz76b.
Import Qz76c.
Import Qz772.
Import Qzd8e Qz76f.
Import Qz768.
Import Qz531 Qz1a0 Qzd8f.
Import Qzd90 Qz537 Qz198 Qz96.
Import Qzd91 Qzd92 Qz3c6.
Import Qzd93.
Import Qz76d Qz770 Qzd95 Qzd94.
Import Qzd96 Qzdff Qzd81 Qza0f Qza0c Qza12 Qz819 Qz81e Qz7e7 Qz515 Qz1c0 Qz12c Qz192.
Import Qz80b Qz81d Qz559 Qz591 Qz545 Qz587.
Import alignment.
Import Qz582 Qze20 Qze22 Qze23 Qzdbe Qza0d Qzdba Qzdb4 Qzdad Qzdb0 Qz592 Qza0e Qz1b6 Qz19f.
Import Qze1f Qze24 Qze26.
Import Qz758 Qze27 Qze28 Qze29 Qza10.
Import Qze2a Qzd8d Qze31 Qz1aa Qz1a8 Qz192.
Import Qz1a67 Qz1a66 Qze32 Qze6a Qze01 Qze00 Qz15d0 Qzd7b Qz84b Qzd7d Qz1568 Qz1770 Qz18cb Qz17d9 Qz1210 Qz15cf Qzf20 Qz1457 Qz1507 Qza12 Qz819 Qzc45 Qzd80 Qzd77 Qzd79 Qzd78 Qz84d Qz89e Qz769 Qz3c6 Qz96 Qza0c Qz12c Qz1bd Qz848 Qz16f6 Qz1a68 Qz136 Qz9b.
Import Parameters.
Import Qzf1f Qzda6.

(* Repacking the warm driver invariant across the returning access rollback. *)

Lemma group_owners_weaken {F}(s:state 64 F)hp(small big:word 64->N->Prop)rs:
(forall b n,small b n ->big b n) ->reusable_instance_group s hp big rs ->reusable_instance_group s hp small rs.
Proof.
intros Sub(Each & Pair);split;[|exact Pair].
intros r In;destruct(Each r In)as(Rd & Ap);split;[exact Rd|].
intros b n c k Sm Seg;exact(Ap b n c k(Sub b n Sm)Seg).
Qed.

Lemma writes_apart_cells (m m':word_heap) rA rK q:
writes_within(fun a=>instance_cell rA a \/instance_cell rK a)m m' ->
apart_from(instance_segments rA)q ->apart_from(instance_segments rK)q ->
forall b len cell,instance_segments q b len ->contained_word b len cell ->m' cell=m cell.
Proof.
intros W ApA ApK b len cell Sq Cq;apply W;intros[(c & k & Sa & Ca)|(c & k & Sk & Ck)].
- pose proof(ApA c k b len Sa Sq)as X;unfold segment_apart,contained_word in *;lia.
- pose proof(ApK c k b len Sk Sq)as X;unfold segment_apart,contained_word in *;lia.
Qed.

Lemma nodup_same_member (l:list table_instance) x y:
List.NoDup(map table_address l) ->List.In x l ->List.In y l ->table_address x=table_address y ->x=y.
Proof.
induction l as[|h tl IH];intros U Ix Iy E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct Ix as[<-|Ix],Iy as[<-|Iy];auto.
- exfalso;apply Nh;rewrite E;apply in_map;exact Iy.
- exfalso;apply Nh;rewrite <-E;apply in_map;exact Ix.
Qed.

Lemma nodup_pair_distinct (pre:list table_instance) a b:
List.NoDup(map table_address(pre++[a;b])) ->table_address a<>table_address b.
Proof.
intros U E;rewrite map_app in U;apply NoDup_app_remove_l in U;cbn in U.
inversion U as[|? ? Na _];subst;apply Na;rewrite E;left;reflexivity.
Qed.

Lemma nodup_app_distinct (l1 l2:list table_instance) x y:
List.NoDup(map table_address(l1++l2)) ->List.In x l1 ->List.In y l2 ->table_address x<>table_address y.
Proof.
induction l1 as[|h tl IH];intros U I1 I2 E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct I1 as[<-|I1].
- apply Nh;rewrite E;rewrite map_app;apply in_or_app;right;apply in_map;exact I2.
- exact(IH Ut I1 I2 E).
Qed.




(* The child+176 exclusion from the child record's placement: the record lies in scratch at or above
   heap_limit, while every ready row (replacement arrays included) ends below hp <= heap_limit. *)
Lemma frame_record_excludes_row {F}(s:state 64 F)hp r child:
frame_record child ->reusable_instance_ready s hp r ->w2n hp<=w2n heap_limit ->~instance_cell r(child+n2w 176)%w.
Proof.
intros(Lo & Hi & _)Rd Lim(c & k & Sg & C1 & C2).
pose proof(ready_segments_below s hp r c k Rd Sg)as Below.
pose proof limit_scratch as LS.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Fit:w2n child+176<dimword 64)by(unfold scratchEnd in Hi;lia).
rewrite frame_slot_offset in C1,C2 by exact Fit.
unfold scratchStart in *;lia.
Qed.

(* Finish-site form: the slot identities from child_message_links (load_table) plus the words held by the
   two child slots, and the exclusion from the child record's placement. *)



(* Every memory cell holds a word (load_cell_word), so the slot words come for free. *)
End Qz1a69.

Module Qz1a6a.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
Import Qzda6 Qzf1f.
Import Qz145a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz136.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz12c.
Import asm.
Import Qz1e.
Import Qz769.
Import Qz1a0.
Import Qz96.
Import Qzd81 Qza0c Qza12 Qz819 Qz12c.
Import alignment.
Import Qz1a67 Qz15d0 Qzd7b Qz84b Qz17d9 Qz1210 Qzf20 Qza12 Qz819 Qzc45 Qzd80 Qzd77 Qzd79 Qzd78 Qz84d Qz89e Qz769 Qz96 Qza0c Qz12c Qz848 Qz136.
Import Parameters.
Import Qzf1f Qzda6.
(* Repacking the warm driver invariant across the returning access rollback. *)

Import Qz1a59 Qz1a57 Qz1a69 Qz18ca Qz19b9 Qz14fe Qz1566 Qz14fd Qz13fc Qzf0f Qz258.
(* Truncating either warm table is above the catalog read frontier. This
   argument needs no warm row coverage in the directory's segment list. *)
Theorem beacon_access_rollback {F}(s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
message_warm_order s msg ->linked_slot s msg 152 ->linked_slot s msg 160 ->
child_message_links s child msg ->
frame_record child ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
message_warm_order t msg /\linked_slot t msg 152 /\linked_slot t msg 160 /\
(forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ch Cover(RT & WC & Prot & h & st & H & Nx & Rst & Upper)HO L152 L160 (A168 & A176) Fr Run.
assert(C168:gas_cell s child 168=gas_cell s msg 152)by(rewrite !load_cell_word,A168;reflexivity).
assert(C176:gas_cell s child 176=gas_cell s msg 160)by(rewrite !load_cell_word,A176;reflexivity).
pose proof RT as(hp & old & fresh & warm & Hp & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & Bo & Bf & Bw & G & U & OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in *.
assert(Layout:runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(group_owners_weaken s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:table_address wA<>table_address wK)by exact(nodup_pair_distinct _ _ _ U).
pose proof RepA as((_ & SA0) & _ & _);pose proof RepK as((_ & SK0) & _ & _);cbn[record_offset]in SA0,SK0.

destruct(L152 hp Hp)as(r1 & S1 & T1).
assert(E1:r1=wA).
{ apply(nodup_same_member members);[exact U| |exact IA|].
- exact(linked_slot_in_items s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2 & S2 & T2).
assert(E2:r2=wK).
{ apply(nodup_same_member members);[exact U| |exact IK|].
- exact(linked_slot_in_items s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:gas_cell s child 168=Word(table_address wA))by(rewrite C168;exact S1).
assert(SK:gas_cell s child 176=Word(table_address wK))by(rewrite C176;exact S2).
pose proof(frame_record_excludes_row s hp wA child Fr (proj1 T1) Lim)as K176.
destruct(rollback_access_runtime s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt & TAt & TKt & Dt & Bt & Keep & Keys).
pose proof(rollback_access_writes s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,heap_ptr_at t hp0 ->hp0=hp)by(intros hp0 H0;unfold heap_ptr_at in *;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(MsgMem:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Le;apply(Keep fence(w2n first-w2n fence));[exact OwnMsg|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(Slot:forall base off len v,owns base len ->w2n base+len<=dimword 64 ->off+8<=len ->gas_cell s base off=v ->gas_cell t base off=v).
{ intros base off len v O Fit Le S;unfold gas_cell in *;rewrite(Keep base len _ O);[exact S|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(Fbs:table_bindings_frame s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:table_bindings_frame s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:table_bindings_frame s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold contained_word in *;lia]. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Bwt:List.Forall2(represents_block_row t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(RTt:runtime_tables_owning t bs tx msg fence first owns).
{ exists hp,old,fresh,[wA;wK].
exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
assert(Other:forall q,List.In q members ->table_address q<>table_address wA ->table_address q<>table_address wK ->
forall b len cell,instance_segments q b len ->contained_word b len cell ->memory t cell=memory s cell).
{ intros q I NA NK;exact(writes_apart_cells _ _ wA wK q W(proj2 G q wA I IA NA)(proj2 G q wK I IK NK)). }
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ pose proof HO as(A & K);unfold load_table in A,K;unfold gas_cell in S1,S2;rewrite S1 in A,K;rewrite S2 in K.
change(w2n msg+176<=w2n(table_address wA))in A.
change(w2n(table_address wA)+88<=w2n(table_address wK))in K.
intros a End;apply W;intros[(b & len & Seg & C)|(b & len & Seg & C)];unfold contained_word in C.
- pose proof(reusable_table_start s hp wA b len (proj1 T1)Seg);lia.
- pose proof(reusable_table_start s hp wK b len (proj1 T2)Seg);lia. }
assert(Names:forall k,List.In k[strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_rollback_child_access)
ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
assert(Preserve:forall ix,instance_ready s hp ix ->
(forall b len,instance_segments ix b len ->w2n b+len<=w2n fence) ->instance_ready t hp ix).
{ intros ix (Base & Wd & Wide & Live) Ceiling.
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes ix)_ Live(N.le_refl _) Wd eq_refl Dt Bt).
intros b len a Seg C;specialize(Ceiling b len Seg);unfold contained_word in C;apply Early;lia. }
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof(Preserve st Rst Upper)as RstV.
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)))by(rewrite Names by(cbn;tauto);exact Nx).
assert(Storage:storage_index_protected t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' hp ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t hp r)by(intros r I;exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))).

assert(Eo:old'=old).
{ refine(eq_sym(reusable_rows_unique t hp hp' bs _ old old' Bot B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(reusable_rows_unique t hp hp' tx _ fresh fresh' Bft T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp Bo Bf(fun r I=>proj1(proj1 G r(in_or_app _ _ _(or_introl I))))Nx Rst). }
assert(MsgW:forall off v,off+8<=176 ->gas_cell s msg off=v ->gas_cell t msg off=v).
{ intros off v Le S;unfold gas_cell in *;rewrite(MsgMem off Le);exact S. }
split.
2:{ split;[unfold message_warm_order,load_table in *;rewrite(MsgMem 152 ltac:(lia)),(MsgMem 160 ltac:(lia));exact HO|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wA;split;[exact(MsgW 152 _ ltac:(lia)S1)|exact TAt]|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wK;split;[exact(MsgW 160 _ ltac:(lia)S2)|exact TKt]|exact(conj Early Keep)]. }
split;[exact RTt|split;[|split;[exact Storage|exists hp,st;exact(conj Hpt(conj Nt(conj RstV Upper)))]]].
destruct WC as(hc & segments & records & zones & oldc & freshc & index & Hc & Dir & Boc & Bfc & Grc & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(Eh:hc=hp)by(unfold heap_ptr_at in *;rewrite Hp in Hc;inversion Hc;reflexivity).
subst hc.
assert(Eo:oldc=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ oldc old Boc Bo);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_introl I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:freshc=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ freshc fresh Bfc Bf);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
subst oldc freshc.
assert(Parts:forall b len,directory_read_piece s hp dir segments records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L High];pose proof(proj1 Reads b len Piece);apply Early;lia. }
pose proof(catalog_directory_piece_frame s t hp hp dir segments segments records zones Dir M Dt Bt Hpt
(N.le_refl _)(or_introl eq_refl)(Names _ (or_introl eq_refl)) Parts)as Dirt.
pose proof(Preserve index Ready(proj2 Reads index Name Ready))as Readyt.
pose proof(Names _ (or_intror(or_introl eq_refl)))as Idx.
pose proof(eq_trans Idx Name)as Namet.
pose proof(catalog_reads_before_frame s t hp hp dir segments segments records zones(w2n fence)index Dir Reads Parts Name Idx Ready Readyt)as Readst.
assert(Grt:reusable_instance_group t hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ split;[|exact(proj2 Grc)].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))|exact(proj2(proj1 Grc r I))]. }
assert(Strongt:forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell t tx i=Word(table_address r)) ->instance_ready t hp r).
{ intros r I C.
assert(Cs:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct C as[O|(i & Ii & Gi)];[left;exact O|right;exists i;split;[exact Ii|]].
assert(Li:i+8<=72)by(cbn in Ii;repeat destruct Ii as[<-|Ii];try contradiction;lia).
unfold gas_cell in *;rewrite<-(Keep tx 72(tx+n2w i)%w OwnTx);[exact Gi|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
pose proof(Strong r I Cs)as(Base & Width0 & Wide & Contents).
assert(Ir:List.In r members)by(apply in_or_app;left;exact I).
assert(NA:table_address r<>table_address wA)by exact(nodup_app_distinct _ _ r wA U I(or_introl eq_refl)).
assert(NK:table_address r<>table_address wK)by exact(nodup_app_distinct _ _ r wK U I(or_intror(or_introl eq_refl))).
split;[exact Base|split;[exact Width0|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _(table_lanes r)_ Contents(N.le_refl _)Width0 eq_refl Dt Bt _).
exact(Other r Ir NA NK). }
exists hp,segments,records,zones,old,fresh,index.
exact(conj Hpt(conj Dirt(conj Bot(conj Bft(conj Grt(conj Strongt(conj Sep(conj Namet(conj Width(conj Start(conj Readyt(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions Readst))))))))))))))))).
Qed.

Import Qz1a5c Qz118b Qz19c8 Qz15af.
Corollary beacon_rollback_orders {F}(head s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->linked_slot s msg 152 ->linked_slot s msg 160 ->
child_message_links s child msg ->frame_record child ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\linked_slot t msg 152 /\linked_slot t msg 160.
Proof.
intros M Ch Cover Inv ((Warm & Fields) & Old) AA AK Links Fr Run.
destruct(beacon_access_rollback s t child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns
M Ch Cover Inv Warm AA AK Links Fr Run)as(Post & WarmT & At & Kt & Early & Keep).
split;[exact Post|split;[|exact(conj At Kt)]].
pose proof(proj1 Inv)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(w2n_lt h);pose proof(w2n_lt fence).
split.
- split;[exact WarmT|apply(transaction_field_floor_frame s t tx Fields)].
intros spec I;pose proof(tx_record_offsets spec I);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
- intros a E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Limit pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Limit bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as B.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(lia) ltac:(lia) E)as(b & len & R & Within).
exact(eq_trans(Keep b len a(C b len R)Within)(Old a E)).
Qed.
End Qz1a6a.

Module Qz1a6b.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
Import Qzda6 Qzf1f.
Import Qz145a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz136.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1a59 Qz1a6a Qz1a5c Qz1a5b Qz136 Qzf11 Qzf1f Qz1724 Qzda6 Qz49b Qz49c Qz1e Qz17d9 Qzd80 Qzd77 Qzf20 Qz1dd Qz1a0 Qz12c Qza0 Qz769.

Import Qze32.
Lemma beacon_link_frame {F}(s t:state 64 F)msg off:
state_frame t=state_frame s ->linked_slot s msg off ->linked_slot t msg off.
Proof.
intros E Link hp H;change(heap_ptr_at(state_frame t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r & Slot & Row);exists r;split;[|exact(truncate_row_frame s t hp r E Row)].
unfold gas_cell;rewrite(f_equal (@memory 64 F)E:memory t=memory s);exact Slot.
Qed.

Theorem beacon_rollback_call {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->child_access_rows s bound child account storage ->
child_message_links s child msg ->frame_record child ->
evaluate(rollback_child_call,s)=(None,t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\linked_slot t msg 152 /\linked_slot t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
pose proof(proj1 Inv)as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Gr & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_ & A & K).
pose proof Access as(AT & KT & _);pose proof Links as(LA & LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:linked_slot s msg 152).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists account;split;[rewrite AT,LA;apply load_cell_word|exact A]. }
assert(AK:linked_slot s msg 160).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists storage;split;[rewrite KT,LK;apply load_cell_word|exact K]. }
destruct(beacon_rollback_orders head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(beacon_runtime_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(driver_orders_memory bs pl bo msg tx head s en eq_refl Orders)
(beacon_link_frame s en msg 152 eq_refl AA)(beacon_link_frame s en msg 160 eq_refl AK) Links Fr Body)as(Post & Q & AA' & AK').
set(u:=set_locals(locals s)last).
split;[exact(beacon_runtime_frame last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(driver_orders_memory bs pl bo msg tx head last u eq_refl Q)|exact(conj(beacon_link_frame last u msg 152 eq_refl AA')(beacon_link_frame last u msg 160 eq_refl AK'))].
Qed.
End Qz1a6b.

Module Qz1a6c.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
Import Qz4a2 Qz258.
Import Qzda6 Qzf1f.
Import Qz145a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz136.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1a59 Qz1a6a Qz1a5c Qz1a5b Qz136 Qzf11 Qzf1f Qz1724 Qzda6 Qz49b Qz49c Qz1e Qz17d9 Qzd80 Qzd77 Qzf20 Qz1dd Qz1a0 Qz12c Qza0 Qz769.


Import Qz1a6b Qz1a5a Qz13fd Qz13fc Qz9b Qz96 Qz1223 Qzd9f Qzd7d.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition beacon_state (s:state 64 F):=
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s /\
driver_orders bs pl bo msg tx head s.

Lemma beacon_heap_transfer(s t:state 64 F):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
beacon_state s ->beacon_state t.
Proof.
intros M D B Keys St Words ((Tables & Catalog & Storage) & Orders).
pose proof Tables as(hp & os & fs & ws & H & A & Max & _).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(catalog_from_older_heap s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns
M D B Keys H Low (fun _ _ W=>or_introl W) Tables Catalog)as(T' & C').
split;[|exact(driver_orders_low head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as <-;exact(Low a L).
Qed.

Lemma beacon_failed_accounting(s t:state 64 F)parent r:
mapped s ->active_child s parent ->frame_record parent ->
evaluate(failed_accounting,s)=(r,t) ->beacon_state s ->beacon_state t.
Proof.
intros M Act (Low & High & _) Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(beacon_heap_transfer s t M D B (fun k _=>failed_accounting_key s t r k(proj1 M)Run)
(failed_accounting_key s t r _ (proj1 M)Run));[|exact Inv].
intros a Bound;apply(failed_accounting_frame s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.







End Accounting.
End Qz1a6c.

Module Qz1a6d.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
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
Import Qz96 Qzf Qzd Qzb Qz1e Qz1a0 Qz84d Qz848 Qz12c Qzc45 Qza12 Qz89e Qza0c Qz819 Qzd79 Qzd78 Qzd7b Qzd80 Qzd7d Qz192 Qzd8d Qze01 Qze00 Qzd81 Qza0f Qze02 Qzd77 Qz15d0 Qz1a63 Qz1a64 Qz1a65 Qze2a Qz13fc Qz145a Qz1a57 Qz19b9 Qzf0f Qz258 Qze32 Qz1a6c Qz118b Qz15af.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_tx_delete {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M ((Tables & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) & (Warm0 & Fields) & Old) Spec Mut Slot (hq & row & Hq & Erow & Trunc) Arg Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).

destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(row_binding_member s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:has_word s(strlit "t")(table_address r))by(congruence).
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence) ret M Dir Reads (Sep r I) I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(linked_member_delete s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s). }
assert(GroupT:reusable_instance_group t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(runtime_mutated_member s t hp reg (old++pre) r post Group Unique Dom Byte (runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(represents_list_kept s t bs _ old 80 Dom ltac:(lia) block_offsets);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(represents_list_kept s t tx _ fresh 72 Dom ltac:(lia) tx_offsets);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold heap_ptr_at in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_ & Protect & _).
assert(RstV:instance_ready t hp st).
{ destruct Rst as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run).
intros(c & k & Hit & Cont).
pose proof(Protect c k b len (or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold segment_apart,contained_word in *;lia. }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Storage:storage_index_protected t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' hp ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(reusable_rows_unique t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(reusable_rows_unique t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+ exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
+ exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Lemma journal_mutable_spec off:List.In off [16;32;48;64] ->
exists spec,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
Proof.
intros [<-|[<-|[<-|[<-|[]]]]].
- exists(Build_record_table 16 20 24 32).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 32 20 24 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 48 32 32 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 64 52 56 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
Qed.
End Qz1a6d.

Module Qz1a6e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qza12 Qz819 Qz1a0 Qz12c Qz1e Qzb Qzd.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz123c Qz281 Qze00.
Import SourceSemantics.
Import Qzf Qz1e Qz12c Qz1a0.
Local Opaque evaluate guest_table.

Import Qzf20 Qzf0f Qzd7b Qze32 Qz1a6d Qz169b Qza0.
(* The packet's runtime reservation already separates the transaction targets.
   Only storage rows selected by an actual undo may need a separate frame. *)
Lemma undo_region {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:
runtime_tables_owning en bs tx msg fence first owns ->owns b len ->
mapped en ->heap_ptr_at en hp ->table_address r=tab ->truncate_row en hp r ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/
(forall c k,instance_segments r c k ->segment_apart b len c k)) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
forall a,contained_word b len a ->memory fin a=memory en a.
Proof.
intros(h & old & fresh & warm & H & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
O M P Addr (Ready & _) Hit T K Run a A.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
assert(Clear:forall c k,instance_segments r c k ->segment_apart b len c k).
{ destruct Hit as[(off & Ioff & Slot)|Cl];[|exact Cl].
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);subst off.
destruct(row_binding_member en tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R & Apart).
assert(item=r)by(apply(reusable_address_unique en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Ready(proj1 M)T Del).
intros(c & k & HitSeg & W);pose proof(Clear c k HitSeg);unfold contained_word,segment_apart in *;lia.
- apply(separated_row_set_word en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L & N & E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(apart_as_segments (fun b' len'=>b'=b /\len'=len) r));[|auto].
intros b' len' c k [-> ->];exact(Clear c k).
Qed.

Import Qzdec Qz1749.
Definition undo_clear {F}(x:state 64 F)tx log b len:=
forall e w en snap count hp r v,
state_frame e=state_frame x ->has_word e(strlit "snap")snap ->
eval(set_locals(locals e)x)restore_arg=Some(ValWord snap) ->
witer Qz281.journal_guard journal_body e w ->eval w Qz281.journal_guard=Some(ValWord v) ->v<>n2w 0 ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
gas_cell w(journal_slot log(count-n2w 1)%w)0=Word(table_address r) ->
heap_ptr_at en hp ->truncate_row en hp r ->table_bytes r=32 ->
~(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word(table_address r)) ->
forall c k,instance_segments r c k ->segment_apart b len c k.

Definition reserved_undo_words {F}(x y:state 64 F)bs tx msg fence first log:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
forall b len,owns b len ->undo_clear x tx log b len ->
forall a,contained_word b len a ->memory y a=memory x a.

Lemma undo_words_frame {F}(x y z:state 64 F)bs tx msg fence first log:
state_frame z=state_frame y ->reserved_undo_words x y bs tx msg fence first log ->
reserved_undo_words x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.

Lemma undo_words_same {F}(x y:state 64 F)bs tx msg fence first log:
state_frame y=state_frame x ->reserved_undo_words x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End Qz1a6e.

Module Qz1a6f.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c.
Import Qzf0f Qz848 Qza0f.

Import Qz176f Qzf20 Qzd81 Qza12 Qz1a0.

(* Extend the regions owned by the runtime tables with extra regions that every group table avoids and that lie in the heap. *)
Theorem runtime_tables_extend {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall hp old fresh warm,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->apart_from X r) ->
(forall b len,X b len ->88<=w2n b /\24<=len /\forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp) ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds) Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R & A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L & S & E);exact(conj L(conj S(E h H)))].
Qed.
End Qz1a6f.

Module Qz1a70.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1210 Qza0 Qz1a0 Qz9b.
Open Scope N_scope.


Import Qzf20 Qz1a0.
Import Qz1a6f Qz1569 Qz1a68.
Definition preserves_reservations {F}(x y:state 64 F)bs tx msg fence first:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning y bs tx msg fence first owns.

Lemma preserve_reservations_frame {F}(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->preserves_reservations x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(runtime_tables_heap_frame x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.

Lemma join_reservations {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
apply(runtime_tables_extend s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L & K & E);split;[exact L|split;[exact K|]].
intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact E.
Qed.

Import Qz19ce Qz281.
Lemma preserve_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first:
preserves_reservations x y bs tx msg fence first ->preserves_reservations y z bs tx msg fence first ->
preserves_reservations x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.

Lemma preserve_reservations_count {F}(x y:state 64 F)bs tx msg fence first(count:word 64):
state_frame y=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->
preserves_reservations x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(runtime_tables_heap_frame x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.

Lemma layout_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->heap_ptr_at t stop ->
aligned 3 stop ->w2n h<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _) P Al Span BG TG D B LK owns R.
refine(reserved_tables_across_layout_frame s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s h h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s h h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s h h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End Qz1a70.

Module Qz1a71.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd80 Qz80b Qze6d Qz1178 Qze35 Qz1bd Qza1 Qz117a Qzf26 Qz1179 Qz117e Qz817 Qzd81 Qz117f Qz819 Qza12 Qzf8b Qz1a0 Qze32.

Import Qz12c Qzd Qzb Qz1e Qze02 Qz848 Qz9b.

Open Scope N_scope.

Import Qz80c Qz1615 Qza0c Qz817 Qz80b Qzdcc Qzf8b.
Definition resident_read_key (hp:word 64) r key:=let a:=table_arrays_at r in
resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r).
Lemma widen_resident_read_key hp stop r key:
resident_read_key hp r key ->w2n hp<=w2n stop ->resident_read_key stop r key.
Proof.
intros(Foot & End & Apart) Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma relocated_resident_read_key {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
resident_table_query(table_address r)keys(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r) ->
w2n keys<=w2n stop ->truncate_row t stop q ->resident_read_key stop q key.
Proof.
intros a q (Foot & End & _) Grow ((Base & Width & Str & Min & Ak & An & Ao & Roof & pos & next & live & slots & Lay & Rest) & Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B & H);split;[lia|exact H].
- split;[change(w2n key+table_bytes r<=w2n stop);lia|].
exact(query_before_arrays t (table_address q) keys nodes order pos (table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))key Lay Foot End).
Qed.
Theorem runtime_resident_read_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
resident_read_key stop target key /\table_address target=table_address r /\
table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(runtime_read_set_result s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
(fun stop target=>resident_read_key stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(widen_resident_read_key hp);assumption.
- destruct(resident_query_truncate_result s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns & ord & stop & Next & Al & Grown)];[now left|].
destruct(setter_layout_globals s t hp ret Map Ptr Align Limit Run)as(_ & top & H & _ & Span).
unfold heap_ptr_at in H,Next;rewrite Next in H;injection H as <-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(relocated_resident_read_key t stop r hp ns ord key Q (proj1 Span) Grown)))).
Qed.
End Qz1a71.

Module Qz1a72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd7a Qza12 Qz819 Qz1a0 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qz12c Qz1e Qzb Qzd.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzf20 Qzd81 Qzd80 Qzf0f.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18c3 Qz1569.
Import Qze32.
Import Qz162e Qz193a.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\journal_key_region hp r key.
Lemma undo_key_at {F}(s:state 64 F)dst key hp r:
undo_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\journal_key_region hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Import Qz1a71.
Definition resident_tx_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\resident_read_key hp r key.
Lemma resident_tx_key_at {F}(s:state 64 F)dst key hp r:
resident_tx_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\resident_read_key hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Lemma resident_from_undo {F}(s:state 64 F)dst key:undo_key s dst key ->resident_tx_key s dst key.
Proof.
intros(hp & r & H & A & R & Q);exists hp,r;exact(conj H(conj A(conj R(journal_region_query hp r key Q)))).
Qed.
Theorem resident_tx_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(resident_tx_key_at s dst key hp target Supported Ptr ltac:(congruence) Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(insert_linked_row_resident s t hp owns target (front++tail) key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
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
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem undo_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->undo_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec (resident_from_undo s dst key K)).
Qed.
End Qz1a72.

Module Qz1a73.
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
Import Qzf Qzd Qzb Qz1e Qz1a0 Qz848 Qz12c Qzc45 Qza12 Qz89e Qzd80 Qzd81 Qze02 Qz1a63 Qze2a Qzf0f Qze32.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1a70 Qz1a72 Qz18d2.
Lemma delete_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot (hq & row & Hq & Erow & Trunc) Arg Run X Rx.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(join_reservations s bs tx msg fence first base X Rt Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
exact After.
Qed.

Lemma set_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(join_reservations s bs tx msg fence first base X Rt Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(undo_tables s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End Qz1a73.

Module Qz1a74.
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
Import Qza01 Qz150d Qzd71 Qzd5b Qz12c Qz45e.
Open Scope N_scope.

Import alignment.
Import Qz1564 Qzd7f Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qz1a57.
Theorem lookup_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(reusable_rows_unique s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(reusable_rows_unique s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(Cap b len Seg);apply Write;lia. }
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
End Qz1a74.

Module Qz1a75.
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
Open Scope N_scope.
Import Qz9b.
Import Qz145a.
Import Qz166b.
Import Qz819.
Import Qz848.
Import Qza0.
Import Qz13fc.
Import Qzd81.
Import Qz1a0.
Import Qz1a56 Qz176f Qz1a25 Qzf0f Qzd8d Qz197e Qz1a28 Qz1a23 Qz1a3e Qz19cd Qz176e Qz1457 Qzc45 Qz89e Qz84d Qza12 Qz12c Qz1bd.

Import Qzdff Qz1a57 Qzf20 Qz1568 Qz1a58 Qz1997 Qz1949 Qzd77 Qz769 Qza0c Qz96.

Import Qz1a59 Qz1a74 Qz19ce Qz1210 Qz1e3 Qz1e.
(* A return buffer may overlap untracked heap words. Keep just the two
   index frontiers and the locations used to interpret the table rows. *)
Theorem beacon_lookup_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(reserved_tables_across_layout_frame s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(reusable_rows_unique s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(reusable_rows_unique s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(reusable_rows_unique s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(lookup_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span) ltac:(lia) BsTx Ac (Names false) Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+ assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span) W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qz1a75.

Module Qz1a76.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
Import Qz1a70.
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
Import Qz96 Qzf Qzd Qzb Qz1e Qz1a0 Qz12c Qza12 Qz819 Qzd80 Qzd7d Qzd8d Qze00 Qzd81 Qzd77 Qz13fc Qz1a57 Qz19b9 Qz258 Qz1a6c Qz118b Qz15af.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz172c Qz172a Qz1a75 Qz1935 Qz281 Qz15fd Qza0 Qze03 Qz18ca Qz1210.
Theorem beacon_inner_delete {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame s=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->w2n msg+176<=w2n tab ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame Registered Above T Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at s hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:reusable_instance_ready s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
pose proof(runtime_delete_writes s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite(Qze03.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c & k & Seg & Cin).
pose proof(reusable_table_start s hp r c k Rs Seg);unfold contained_word in Cin;lia. }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al (conj(N.le_refl _)Lim) _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm
M Inv Layen Ht Al (conj(N.le_refl _)Lim) _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply Writes;intros(c & k & Seg & Cin).
pose proof(Apart b len c k (or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold segment_apart,contained_word in *;lia.
Qed.
End Qz1a76.

Module Qz1a77.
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
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz5e2 Qz7ad Qz7ca Qz30c Qzd0c Qz9d9 Qzd0d Qzd0e Qzd0f Qzd10 Qz432 Qzd11 Qz9d8 Qz9e8 Qz9f8 Qz45e.
Import Qzd04 Qzd13 Qzafd Qz84f.
Import Qzb14 Qz9db.
Import Qzd03.
Import Qza02 Qza03.
Import Qz26 Qz45f Qzd19 Qza09 Qzcf8 Qzd1c Qzd1d.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd15 Qzd14.
Import Qzd1e Qz50f Qza07 Qzd1f Qza0b Qzd19 Qzd20 Qzd13.
Import Qzd30 Qzd18 Qzd32 Qz9d2 Qzd08 Qzd09 Qzd16.
Import Qz81f Qz81b Qz819 Qz1c0 Qz5be Qz5b4.
Definition before_block(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma before_block_segments {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:
w2n bs<=w2n tab ->insertion_table_layout s tab keys nodes ord pos size stride cap ->
separated_segments (before_block bs) tab stride keys nodes ord cap.
Proof.
intros Low ((N0 & O & H) & K & N1 & Rest) b n Bound.
unfold before_block in Bound;unfold table_outside_segment,segment_apart;repeat split;left;lia.
Qed.
End Qz1a77.

Module Qz1a78.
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
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qz9a2 Qzdff Qze5e.
Import Qze61.
Import Qze65 Qze62.
Import Qzf12 Qz1a77.
Theorem reusable_set_earlier_segment {F}(s t:state 64 F)hp r key value ret base bytes cell:
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(table_address r) ->contained_word base bytes cell ->
memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Rest).
pose proof Lay as((NF & NO & Bound) & KL & KN & _).
apply(reusable_set_segment s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(before_block_segments s (table_address r) (table_address r) _ _ _ pos _ _ _ (N.le_refl _) Lay base bytes Below).
Qed.
End Qz1a78.

Module Qz1a79.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz1de.
Open Scope N_scope.

Import combin.
Import Qz256 Qz209.
Local Opaque evaluate guest_table.
Lemma mem_stores_unmapped (addr:word 64) dm (Outside:~dm addr) ws:
forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as <-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma unmapped_store_word {F}(s t:state 64 F) e e0 r addr:
~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[exact(mem_stores_unmapped _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma unmapped_store_byte {F}(s t:state 64 F) e e0 r addr:
~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[[[w]| |]|];try solve[injection E as <- <-;reflexivity].
unfold mem_store_byte in E;destruct(memory s(byte_align dst));destruct(classical_dec _)as[InD|]in E;injection E as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[subst addr;contradiction|reflexivity].
Qed.
Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:~memaddrs start addr.
Lemma run_unmapped_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(reached_domain _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
exact(unmapped_store_word _ _ _ _ _ _ Outside E)|exact(unmapped_store_byte _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact D.
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
End Footprint.
Theorem guest_unmapped_cell {F}(s t:state 64 F)p r a:
code s=guest_table ->~memaddrs s a ->checked_writes p=true ->
evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(run_unmapped_cell p s a C Out (p,s)(reached_root _ _) Q r t E). Qed.
End Qz1a79.

Module Qz1a7a.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
Import Qz1a70.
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
Import Qz96 Qzf Qzd Qzb Qz1e Qz1a0 Qz12c Qza12 Qz819 Qzd80 Qzd7d Qzd8d Qzd81 Qzd77 Qz13fc Qz1a57 Qz19b9 Qz258 Qz1a6c Qz118b Qz15af.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz172c Qz172a Qz1a75 Qz1935 Qz281 Qz15fd Qza0 Qz1210.
Import Qz123c Qzf8b Qz1a78 Qz1a79 Qz256 Qz7f2 Qz1c.
Theorem beacon_inner_set {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame s=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->w2n msg+176<=w2n tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at s hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:reusable_instance_ready s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(reusable_set_earlier_segment s t hp r key value ret (n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(guest_unmapped_cell s t _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ setter_decl) Run). }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply(separated_row_set_word s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb & Ln & Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len (or_introl O))Within)))).
Qed.
End Qz1a7a.

Module Qz1a7b.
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
Import Qz15e4 Qz15e9 Qz80b Qz81c.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18c3 Qz1569.
Import Qz18b5 Qze2a Qze32.
Definition linked_transaction_target {F}(s:state 64 F)(dst:word 64):=
forall hp row,heap_ptr_at s hp ->table_address row=dst ->
reusable_instance_ready s hp row ->linked_or_empty s row.

Theorem bound_transaction_linked_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->linked_transaction_target s dst ->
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
assert(Rq:truncate_row s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence) Rt))).
assert(Q:forall x,query_words key(table_bytes target)x ->exists b len,other_segments owns(front++tail)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(linked_ordered_insertion s t hp owns front target tail key value ret M ltac:(congruence) Key Val ND Bounds Q ltac:(congruence) Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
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
End Qz1a7b.

Module Qz1a7c.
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
Import Qz15e4 Qz18c3 Qz18ff.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz80b Qz18c5 Qz1773 Qz1900 Qz1770.
Import Qz18e2 Qz176e.
Import Qz1a7b Qz1939 Qze32 Qz1659.
Lemma mutable_field_apart {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(represents_block_row s tx)tx_rows fs ->List.NoDup(map table_address fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->List.In i [8;24;40;56] ->gas_cell s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows /\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];
first [exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer & InP & Eq).
destruct(List.In_nth_error _ _ Member)as(j & J);destruct(List.In_nth_error _ _ InP)as(k & K).
destruct(bound_row_nth _ _ _ j spec Bind J)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ k peer Bind K)as(v & V & (_ & Sv) & _).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as <-;apply Mut;now rewrite Eq.
Qed.
Theorem registered_transaction_linked_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_linked_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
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
assert(Rdy:truncate_row s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence) RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(linked_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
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
End Qz1a7c.

Module Qz1a7d.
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
Import Qzd7a Qza12 Qza0c Qz819 Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qz12c Qz1e Qzb Qzd.
Open Scope N_scope.
Import Qz1507 Qz152a Qz13fc Qz145a.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15da Qzd81 Qzd80 Qzf0f Qz145a Qzd7d Qz1569 Qz1509.
Import Qz18c3.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz258.
Import Qz1a72 Qz1a7c Qz1a59 Qz1566 Qz162e Qz193a.
Theorem resident_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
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
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows freshNew).
{ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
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
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem undo_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(resident_runtime_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut (resident_from_undo s dst key K)).
Qed.
End Qz1a7d.

Module Qz1a7e.
Import Qz1a62 Qz1a61 Qz1a60 Qz45e.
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
Import Qz96 Qzf Qzd Qzb Qz1e Qz848 Qz12c Qz89e Qz819 Qzd79 Qzd78 Qzd80 Qzd7d Qzd77 Qz1a57 Qz19b9 Qz1a6c Qz118b Qz15af.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1a72 Qz1a7d.
Theorem beacon_resident_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
resident_tx_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Spec Mut Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(resident_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O) M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Theorem beacon_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(beacon_resident_tx_set head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot (resident_from_undo s tab key K)).
Qed.
End Qz1a7e.

Module Qz1a7f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz848 Qz1a0 Qz1bd Qz819 Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz89e.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz819.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qza01.
Import Qza12 Qzd7b.
Import Qze32 Qzd80.

Import Qz116b.
Import Qze6d Qzf0f Qze6a.
Import Qz84d.
Import Qzc45.
Import Qz1170.
Import Qz1210 Qz819.
Import Qz17d9.
Definition beacon_reads {F}(s:state 64 F)bs tx msg:=
linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx /\linked_slot s msg 152 /\linked_slot s msg 160.
Definition undo_peer {F}(s:state 64 F)tx (old warm:list table_instance) r:=
List.In r old \/List.In r warm \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r).
Definition undo_read_cell {F}(s:state 64 F)bs tx msg old fresh warm a:=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\undo_peer s tx old warm r /\instance_segments r b len /\contained_word b len a.

Lemma undo_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;24;40;56]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member Safe base Off Slot R Grow Dom Byte Keep.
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
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+ left;rewrite ListEq;apply in_elt.
+ right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem undo_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto) ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma undo_message_slot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off [152;160] ->linked_slot s msg off ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->linked_slot t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & W & Gr & _).
apply(linked_slot_keep s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows /\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd account_index_table message_access_rows)|exists(List.hd account_index_table(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec & In & E).
destruct(row_binding_member s msg _ _ spec W In)as(pre & q & post & Eq & (_ & Sq) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem beacon_reads_keep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->beacon_reads s bs tx msg ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->beacon_reads t bs tx msg.
Proof.
intros Lay P Grow D B (Cache & Idx & Aa & Ak) K.
destruct(undo_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C & I).
split;[exact C|split;[exact I|split]].
- exact(undo_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B (or_introl eq_refl) Aa K).
- exact(undo_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B (or_intror(or_introl eq_refl)) Ak K).
Qed.
End Qz1a7f.
