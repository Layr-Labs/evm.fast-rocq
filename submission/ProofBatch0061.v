From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0014 ProofBatch0003 ProofBatch0041 ProofBatch0045 ProofBatch0010 ProofBatch0007 ProofBatch0059 ProofBatch0027 ProofBatch0058 ProofBatch0060 ProofBatch0039 ProofBatch0040 ProofBatch0012 ProofBatch0038 ProofBatch0021 ProofBatch0011 ProofBatch0023 ProofBatch0028 ProofBatch0025 ProofBatch0037 ProofBatch0029 ProofBatch0008 ProofBatch0022 ProofBatch0016 ProofBatch0026 ProofBatch0001 ProofBatch0024 ProofBatch0031 ProofBatch0034 ProofBatch0032 ProofBatch0050 ProofBatch0052 ProofBatch0053 ProofBatch0044 ProofBatch0048 ProofBatch0049 ProofBatch0043 ProofBatch0036 ProofBatch0042 ProofBatch0051 ProofBatch0055 ProofBatch0054 ProofBatch0056 ProofBatch0005 ProofBatch0035.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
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

Module Qz1100.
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

Import Qz10fe.


Lemma published_list_region {F}(s t:state 64 F)out ad off l data cap width (stop:word 64):
installed_builder_list s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop ->
(forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->installed_builder_list t out ad off l data cap width.
Proof.
intros(Owned & Layout) Small Before End Frame.
assert(Keep:forall a,cells(published_builder_list ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a [->|(j & In & ->)];[apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(carried_builder_list s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End Qz1100.

Module Qz1101.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Lemma publish_table_key {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(ensure_publish,s)=(Some(panSem.Return rv),t) ->
exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\has_word s(strlit "addr")key.
Proof.
intros C Run;destruct(returning_sequence (Call(Some(None,None))_ _) _ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(returning_local_call s mid None _ _ Call)as(b & ls & sh & v & z & (vs & Args & Look & Tick) & E & Frame & Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as <-|discriminate Args].
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;
inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qz17c.entry_ok(strlit "bal_accounts")after_builder_name)(functions guestAst)=true /\keeps_key(strlit "bal_accounts")after_builder_name ensure_fields=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1101.

Module Qz1102.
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
Import Qz65a Qz672 Qz670 Qz66f Qz662.
Import Qz188.
Import Qz678 Qz68e Qz676 Qz184 Qz682.
Import Qz68f Qz690 Qz68b Qz683.
Import Qz691 Qz10f6.
Definition builder_segments_agree {F}(s t:state 64 F)(segments:word 64->N->Prop):=
forall b len a,segments b len ->contained_word b len a ->memory t a=memory s a.
Definition framed_builder_value {F}(s:state 64 F) segments (owns:state 64 F->word 64->Prop) value:=
forall t,builder_segments_agree s t segments ->owns t value.
Definition builder_index {F}(s:state 64 F) heap tab size stride segments owns:=
empty_owned_table s heap tab size stride segments \/
(owned_heap_table s heap tab size stride (separated_segments segments tab stride) /\
owned_terminal_table s tab (n2w size*n2w 8)%w (framed_builder_value s segments owns)).
Theorem publish_builder_index {F}(s t:state 64 F) tab heap key value ret size stride lanes segments owns:
builder_index s heap tab size stride segments owns ->framed_builder_value s segments owns value ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key size a ->exists b len,segments b len /\contained_word b len a) ->
w2n key+size<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
builder_index t stop tab size stride segments owns /\outer_values t tab (owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments segments tab stride) /\
forall b len a,segments b len ->contained_word b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live & _)].
- destruct(first_owned_table_insert s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run) as(H & Live & Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(insert_around_segments s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)
as((stop & Ptr & Al & End & Post) & Frame);exists stop;auto 7. }
destruct Write as(stop & Ptr & Al & End & Post & Frame).
assert(Move:forall v,framed_builder_value s segments owns v ->framed_builder_value t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:owned_terminal_table t tab (n2w size*n2w 8)%w (framed_builder_value t segments owns)).
{ apply(publish_terminal_pointer s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table & Old)];[now left|right;split;[exact Table|exact(terminal_table_mono s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(live_outer_values t tab stop size stride _ _ Post).
exact(terminal_table_mono t tab _ _ _ (fun v Known=>Known t (fun _ _ _ _ _=>eq_refl)) Rows).
Qed.
End Qz1102.

Module Qz1103.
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
Lemma table_segments_fit {F}(s:state 64 F) tab ks ns ord pos size stride cap (heap:word 64):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,table_segment tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros ((Nfloor & Nodes & _) & KeyFloor & Keys & _) End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import Qz693 Qz1102 Qz6a5.
Definition with_builder_region (segments:word 64->N->Prop) (base stop b:word 64) len:=segments b len \/(b=base /\len=w2n stop-w2n base).
Theorem extend_builder_index_above {F}(s t:state 64 F) heap stop tab size stride lanes segments owns floor:
builder_index s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b /\w2n b+len<=w2n heap) ->
(forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
builder_index t stop tab size stride (with_builder_region segments heap stop) owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=with_builder_region segments heap stop).
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments owns v ->framed_builder_value t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a (or_introl Old) InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold gas_cell;apply Same;destruct Empty as(ks & ns & ord & half & ((Nf & Nr & _) & Kf & Kr & _) & _ & _ & _ & _ & _ & _ & End & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
intros b len a Seg [In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn & No & _) & Tk & Kn & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.

Theorem extend_builder_index {F}(s t:state 64 F) heap stop tab size stride lanes segments owns:
builder_index s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(forall b len,segments b len ->w2n b+len<=w2n heap) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->
builder_index t stop tab size stride (with_builder_region segments heap stop) owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(extend_builder_index_above s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width (N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End Qz1103.

Module Qz1104.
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
Definition covers_list_region (regions:word 64->N->Prop)(b:word 64)(len:N):=
exists base size,regions base size /\w2n base<=w2n b /\w2n b+len<=w2n base+size.
Definition resident_account_list {F}(s:state 64 F)regions ad off width:=
exists l data n cap,gas_cell s ad off=Word l /\vector_words s l data n cap /\n<=cap /\0<cap /\0<width /\
w2n ad+40<=w2n l /\w2n l+24<=w2n data /\w2n data+cap*width<=w2n heap_limit /\covers_list_region regions l 24 /\covers_list_region regions data(cap*width).
Definition resident_account_lists {F}(s:state 64 F)regions ad:=
resident_account_list s regions ad 16 40 /\resident_account_list s regions ad 24 16 /\resident_account_list s regions ad 32 24.
Lemma resident_list_at_use {F}(s:state 64 F)regions ad off width l hp frame:
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->owned_below frame hp ->
(forall x,cells frame x ->forall base size,regions base size ->Qz1045.outside_bytes x base size) ->
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap width frame.
Proof.
intros(l' & data & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & (h & k & Head & Hl & Hh) & (b & len & Buf & Bl & Bh)) Local Bound Away.
rewrite Local in Slot;injection Slot as <-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold Qz1045.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Eq by(pose proof(w2n_lt data);lia);
destruct(Away x Own h k Head);lia.
Qed.
Lemma newly_resident_field {F}(s:state 64 F)out regions ad off l data cap width:
w2n ad+40<=w2n l ->installed_builder_list s out ad off l data cap width ->covers_list_region regions l 24 ->
covers_list_region regions data(cap*width) ->resident_account_list s regions ad off width.
Proof.
intros Order ((_ & Field & Header) & Words & Used & Cap & Width & Before & SepH & SepD) H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem account_region_owns_resident_lists {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:
fresh_builder_account s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
framed_builder_value s (with_builder_region segments ad stop)(fun u=>resident_account_lists u(with_builder_region residents ad stop))ad.
Proof.
intros(_ & _ & Bal & Nonce & Code) Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad (w2n stop-w2n ad) a (or_intror(conj eq_refl eq_refl)));unfold contained_word;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->covers_list_region(with_builder_region residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(newly_resident_field u out _ ad 16 l1 d1 4 40);[lia|exact(published_list_region s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia) Before ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
- apply(newly_resident_field u out _ ad 24 l2 d2 4 16);[lia|exact(published_list_region s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia) ltac:(lia) ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
- apply(newly_resident_field u out _ ad 32 l3 d3 2 24);[lia|exact(published_list_region s u out ad 32 l3 d3 2 24 stop Code ltac:(lia) ltac:(lia) ltac:(lia) Frame)|apply Cover;lia|apply Cover;lia].
Qed.

Lemma resident_lists_extend {F}(s:state 64 F)regions ad lo hi:
resident_account_lists s regions ad ->resident_account_lists s(with_builder_region regions lo hi)ad.
Proof.
intros(B & N & C);assert(Extend:forall off width,resident_account_list s regions ad off width ->
resident_account_list s(with_builder_region regions lo hi)ad off width).
{ intros off width(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & (b & k & Head & L & R) & (b' & k' & Buf & L' & R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma resident_builder_index_extend {F}(s:state 64 F)hp tab segments regions lo hi:
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u regions) ->
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u(with_builder_region regions lo hi)).
Proof.
intros[Empty|(Layout & Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(terminal_table_mono s tab _ _ _ _ Values).
intros ptr Known u Same;apply resident_lists_extend;exact(Known u Same).
Qed.
End Qz1104.

Module Qz1105.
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
Import Qz1104.
Inductive account_list_kind := BalanceList | NonceList | CodeList.
Definition account_list_offset kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition account_list_width kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition account_list_segments (l data:word 64) bytes (b:word 64) len:=
(b=l /\len=24) \/(b=data /\len=bytes).
Definition initial_list_segments (l1 l2 l3 d1 d2 d3:word 64) kind:=match kind with
|BalanceList=>account_list_segments l1 d1 160|NonceList=>account_list_segments l2 d2 64|CodeList=>account_list_segments l3 d3 48 end.
Theorem installed_private_list {F}(s:state 64 F)out ad off l data cap width:
w2n ad+40<=w2n l ->installed_builder_list s out ad off l data cap width ->
resident_account_list s(account_list_segments l data(cap*width))ad off width.
Proof.
intros O L;apply(newly_resident_field s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem fresh_private_account_lists {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:
fresh_builder_account s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
let regions:=initial_list_segments l1 l2 l3 d1 d2 d3 in
(forall k,resident_account_list s(regions k)ad(account_list_offset k)(account_list_width k)) /\
(forall k b len,regions k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) /\
forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->segment_apart b len q size.
Proof.
intros(_ & _ & Bal & Nonce & Code) Before L1 D1 L2 D2 L3 End regions;split.
- intros [];[apply(installed_private_list s out ad 16 l1 d1 4 40)|apply(installed_private_list s out ad 24 l2 d2 4 16)|apply(installed_private_list s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+ intros [] b len [(-> & ->)|(-> & ->)];lia.
+ intros [] [] Distinct b len q size [(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold segment_apart;lia.
Qed.
End Qz1105.

Module Qz1106.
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
Definition account_list_reads (ad:word 64) k (zones:word 64->N->Prop) (a:word 64):=
a=(ad+n2w(account_list_offset k))%w \/ exists b len,zones b len /\contained_word b len a.
Lemma resident_list_reads_frame {F}(s t:state 64 F)zones ad k:
resident_account_list s zones ad(account_list_offset k)(account_list_width k) ->
(forall a,account_list_reads ad k zones a ->memory t a=memory s a) ->
resident_account_list t zones ad(account_list_offset k)(account_list_width k).
Proof.
intros(l & data & n & cap & Field & Words & Used & Cap & Width & Order & Before & Span & Head & Buf) Same.
assert(Pub:holds(published_builder_list ad(account_list_offset k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own (i & Off & Eq);change(x=(ad+n2w(account_list_offset k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:account_list_offset k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(frame_slot_offset ad (account_list_offset k)),(frame_slot_offset l i) in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(published_builder_list ad(account_list_offset k)l data n cap)(memory t)).
{ apply(holds_local _ (memory s)(memory t));[|exact Pub].
intros x [F0|(i & Off & ->)];apply Same;[left;exact F0|right].
destruct Head as(b & len & R & Low & High);exists b,len;split;[exact R|unfold contained_word].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_ & Fld & Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End Qz1106.

Module Qz1107.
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

Import Qz10fd Qz682.
Import Qz670 Qz1102 Qz662 Qz66e.
Import Qz676 Qz672.
Theorem publish_account_property_frame {F}(s t:state 64 F)ad heap tab key ret (owns:state 64 F->word 64->Prop) segments:
mapped s ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
has_word s(strlit "ad")ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->has_word s(strlit "addr")key ->
builder_index s heap tab 20 24 segments (fun u=>owns(state_frame u)) ->
framed_builder_value s segments (fun u=>owns(state_frame u)) ad ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_publish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ad /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
builder_index t stop tab 20 24 segments (fun u=>owns(state_frame u)) /\outer_values t tab (owns(state_frame t)) /\owns(state_frame t)ad /\builder_segments_agree s t segments.
Proof.
intros M H Al High Base Ad Tab Key Table New Bounds Query Fit Run.
destruct(returning_sequence (Call(Some(None,None))_ _) _ _ _ _ eq_refl Run)as(mid & Call & Back).
destruct(returning_local_call s mid None _ _ Call)as(b & ls & sh & v & z & Entry & E & Frame & Loc).
destruct Entry as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn [extra.OPT_MMAP eval]in Args;rewrite Tab,Key,Ad in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?en)=_=>set(entry:=en)in * end.
rewrite evaluate_eqn in Back;cbn [evaluate_body eval]in Back;rewrite Loc in Back;change(FLOOKUP(restored_bindings s None (v)) (strlit "ad"))with(FLOOKUP(locals s)(strlit "ad"))in Back;rewrite Ad in Back;injection Back as <- <-.
destruct(publish_builder_index entry z tab heap key ad v 20 24 3 segments (fun u=>owns(state_frame u)) Table New Bounds Query Fit H Al High Base (or_introl(or_introl eq_refl)) eq_refl M eq_refl eq_refl eq_refl E)
as(stop & Ptr & Align & Space & Index & Rows).
assert(Kept:builder_segments_agree entry z segments).
{ destruct Table as[Empty|(Live & _)].
- exact(proj2(proj2(first_owned_table_insert entry z tab heap 20 24 segments key ad v Empty Bounds H High M eq_refl eq_refl eq_refl E))).
- exact(proj2(insert_around_segments entry z tab heap key ad v 20 24 3 segments Live Bounds Query Fit H Al High Base (or_introl(or_introl eq_refl)) eq_refl M eq_refl eq_refl eq_refl E)). }
split;[reflexivity|exists stop;split;[change(heap_ptr_at(state_frame mid)stop);rewrite Frame;exact Ptr|split;[exact Align|split;[exact Space|]]]].
change(builder_index(state_frame mid)stop tab 20 24 segments (fun u=>owns(state_frame u)) /\outer_values(state_frame mid)tab(owns(state_frame mid)) /\owns(state_frame mid)ad /\builder_segments_agree s (state_frame mid) segments);rewrite Frame;exact(conj Index(conj Rows(conj(New z Kept) Kept))).
Qed.
End Qz1107.

Module Qz1108.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz10fb.
Definition account_publish_mark(p:prog 64):=match p with
|Seq(Call _ f [Var Global tab;Var Local addr;Var Local ad])(panLang.Return(Var Local x))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "bal_accounts" /\addr=strlit "addr" /\ad=strlit "ad" /\x=strlit "ad")
|_=>false end.
Example account_publish_observer:forallb(excluded_entry account_publish_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry account_publish_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem account_publish_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_publish s ->
heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap account_publish_mark (proj1 account_publish_observer)(proj2 account_publish_observer)
eq_refl eq_refl eq_refl start s ensure_publish M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End Qz1108.

Module Qz1109.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qzbfc Qze7.
Theorem account_header_allocation {F}(s t:state 64 F)ad accounts key rv:
mapped s ->heap_ptr_at s ad ->sourceBase<=w2n ad ->w2n ad<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
exists entry fin tab1,reached ensure_allocate s ensure_fields entry /\evaluate(ensure_fields,entry)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped entry /\heap_ptr_at entry tab1 /\sourceBase<=w2n tab1<=w2n heap_limit /\aligned 3 tab1 /\
has_word entry(strlit "ad")ad /\w2n ad+40<=w2n tab1 /\FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts) /\
has_word entry(strlit "addr")key /\memory entry=memory s /\memaddrs entry=memaddrs s /\be entry=be s.
Proof.
intros M H Low High Table Key Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root ensure_allocate s) Run)as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => destruct(heap_alloc_return en z (n2w 40) val (proj1 M) eq_refl Call)as(p & Ptr & Grow & Limit & -> & Mem & G) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
set(tab1:=heap_next ad(n2w 40)).
specialize(Grow High);change(w2n ad+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call M).
assert(He:heap_ptr_at entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord accounts));rewrite G,FLOOKUP_UPDATE;exact Table).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Endian & _).
exists entry,u,tab1;split;[exact At|split;[exact Tail|split;[exact Exit|split;[exact Me|split;[exact He|]]]]].
split;[split;[lia|exact Limit]|split;[apply aligned_align|split;[exact(bind_same _ _ _)|split;[exact Grow|split;[exact Te|]]]]].
split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact(conj Mem(conj Dom Endian))].
Qed.
End Qz1109.

Module Qz110a.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz10fb.
Import Qz1108 Qz44a Qz42 Qz10fc Qz61c.
Definition account_mutators:=Eval vm_compute in grow_preparation 12 [strlit "htab_new";strlit "lst_new";strlit "htab_set"].
Definition account_mutator f:=existsb(fun k=>bool_decide(f=k))account_mutators.
Example no_nested_account_publish:forallb(excluded_entry account_publish_mark account_mutator)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition preserves_publish_addr(p:prog 64):=forall F(s t:state 64 F),code s=guest_table ->reached p s ensure_publish t ->
FLOOKUP(locals t)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Lemma excluded_publish_addr p:excludes_site account_publish_mark account_mutator p=true ->preserves_publish_addr p.
Proof.
intros Ex F s t C At;discriminate(excluded_reach account_publish_mark account_mutator no_nested_account_publish _ _ _ _ C Ex At).
Qed.
Lemma seq_publish_addr a p:excludes_site account_publish_mark account_mutator a=true ->
framed(strlit "addr")a=true ->preserves_publish_addr p ->preserves_publish_addr(Seq a p).
Proof.
intros Ex Frame Tail F s t C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- exact(excluded_publish_addr _ Ex F _ _ C More).
- match goal with Run:evaluate(_,_)=_ |- _=>rewrite(Tail F _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Run)C) More);exact(framed_sound _ _ Frame _ _ _ Run Logic.I) end.
Qed.
Lemma binding_publish_addr k sh f args p:account_mutator f=true ->k<>strlit "addr" ->
preserves_publish_addr p ->preserves_publish_addr(DecCall k sh f args p).
Proof.
intros Allowed Other Tail F s t C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(b & u & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body account_publish_mark account_mutator no_nested_account_publish _ _ _ _ _ _ C Enter Allowed)as Ex;
pose proof(excluded_reach account_publish_mark account_mutator no_nested_account_publish _ (set_locals ls(dec_clock s)) _ _ C Ex More)as Bad;discriminate Bad end.
- lazymatch type of More with reached _ ?u _ _=>assert(Cu:code u=guest_table)by(match goal with Run:evaluate(_,_)=_ |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) end);rewrite(Tail F u t Cu More) end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem account_publish_addr:preserves_publish_addr ensure_fields.
Proof.
unfold ensure_fields,ensure_allocate,first_record_value;cbn [function_body guestFn_bal_ensure_account body].
repeat first[apply seq_publish_addr;[vm_compute;reflexivity|reflexivity|]|
apply binding_publish_addr;[vm_compute;reflexivity|discriminate|]|apply excluded_publish_addr;vm_compute;reflexivity].
Qed.
End Qz110a.

Module Qz110b.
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
Import Qzcb7 Qz1104 Qzcb5 Qzd5d.
Definition directory_segments (tab last hp base:word 64) len :=
88<=w2n base /\24<=len /\w2n base+len<=w2n hp /\
(w2n base+len<=w2n tab \/ w2n last<=w2n base).
Theorem initialized_empty_account_directory {F}(s:state 64 F)tab buf hp:
initialized_builder_tables s tab buf builder_rows ->w2n buf<=w2n hp ->
exists last,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last) /\w2n tab+88<=w2n last /\w2n last<=w2n buf /\
empty_owned_table s hp tab 20 24 (directory_segments tab last hp).
Proof.
intros (last & Name & Size & Empty & Rest) Fit.
assert(Index:FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last))by(destruct Rest as(b & Index & _);exact Index).
assert(Low:w2n last<=w2n buf)by(destruct Rest as(b & _ & S & _ & c & _ & T & _ & U);cbn in U;lia).
exists last;split;[exact Name|split;[exact Index|split;[exact Size|split;[exact Low|]]]].
destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros base len (_ & _ & _ & Away);destruct Layout as((TN & NO & _) & TK & KN & _).
unfold table_outside_segment,segment_apart;destruct Away;[repeat split;left;lia|repeat split;right;lia].
Qed.
End Qz110b.

Module Qz110c.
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
Theorem pushed_builder_layout {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let slots:=if spare then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\forall later:word 64,w2n hp<=w2n later ->
builder_list_layout t l base later (count+1) slots width frame.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run;cbn zeta.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Room).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & Count & Keep).
split;[reflexivity|intros later High;split].
+ unfold vector_words;rewrite <-word_add_n2w;split;[|split;[exact Count|]];
unfold gas_cell;rewrite Keep;[exact D|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact K|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
+ split;[lia|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst count.
destruct(full_builder_slot s t l hp cap width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & Base & Number & Capacity & End & Keep).
split;[reflexivity|intros later High;split;[exact(conj Base(conj Number Capacity))|]].
split;[lia|split;[lia|split;[exact Width|split;[nia|]]]].
intros a Own;destruct(Apart a Own)as(Old & Range & Header);split;[lia|split;[left;exact Old|exact Header]].
Qed.
End Qz110c.

Module Qz110d.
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
Import Qz110c Qz1047.
Theorem appended_index_layout {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w /\ w2n l+24<=w2n base /\
forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later (count+1) slots width frame.
Proof.
intros M H High L W Id BeforeData BeforeHeap Layout E;cbn zeta.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_layout entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w width)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
split;[reflexivity|split;[exact Below|]];intros later HighLater.
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*width).
{ unfold ptr;rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia. }
assert(Keep:forall off,off<=16 ->gas_cell u l off=gas_cell z l off).
{ intros off Bound;unfold gas_cell;rewrite Cells;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt base);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))].
change(vector_words u l base (count+1) slots);unfold vector_words;rewrite !Keep by lia;exact Words.
Qed.
End Qz110d.

Module Qz110e.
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
Import Qz1047 Qz88a.
Import Qz110d.
Theorem builder_upsert_layout {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr base used slots,rv=ValWord ptr /\w2n l+24<=w2n base /\ w2n base<=w2n ptr /\w2n ptr+width<=w2n base+slots*width /\
((base=data /\slots=cap) \/(base=hp /\slots=cap*2)) /\ (used=count \/used=count+1) /\forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later used slots width frame.
Proof.
intros M H High L W Id BelowL BelowH Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w,data,count,cap;split;[reflexivity|split;[exact BelowL|]].
rewrite Addr;split;[lia|split;[lia|split;[left;auto|split;[now left|]]]];intros later HighLater.
assert(Mem:memory z=memory s)by exact(f_equal (@memory 64 F) Fr).
split;[change(vector_words z l data count cap);unfold vector_words,gas_cell;rewrite Mem;exact(proj1 Layout)|].
split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a A;destruct(Apart a A)as(Old & Range & Header);split;[lia|exact(conj Range Header)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(appended_index_layout q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq BelowL BelowH Aq Final)as(-> & Below & Post).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
destruct(Post hp (N.le_refl _))as(_ & Size & _ & _ & Limit & _).
assert(Addr:w2n(base+n2w count*n2w width)%w=w2n base+count*width)by(rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
exists(base+n2w count*n2w width)%w,base,(count+1),slots;split;[reflexivity|split;[exact Below|]].
rewrite Addr;split;[lia|split;[nia|split;[unfold base,slots;destruct(count<?cap);auto|split;[now right|exact Post]]]].
Qed.
End Qz110e.

Module Qz110f.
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
Import Qz110e Qz1085 Qz1086.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
End Qz110f.

Module Qz1110.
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
Import Qz110e Qz1085 Qz1086.
Import Qz110f Qz108e Qze6.
Inductive builder_row_kind:= BalanceRow | CodeRow | StorageRow.
Definition row_function kind:=match kind with BalanceRow=>guestFn_add_balance_change|CodeRow=>guestFn_add_code_change|StorageRow=>guestFn_add_storage_write end.
Definition row_width kind:N:=match kind with CodeRow=>24|_=>40 end.
Definition row_list kind:exp 64:=match kind with BalanceRow=>panLang.Load One(increment(strlit "ad")(n2w 16))|CodeRow=>panLang.Load One(increment(strlit "ad")(n2w 32))|StorageRow=>loc "l" end.
Definition row_fields kind:=match kind with BalanceRow=>balance_entry_fields|CodeRow=>code_entry_fields|StorageRow=>storage_value_fields end.
Definition row_update kind:=indexed_row_tail(row_width kind)(row_list kind)(row_fields kind).


Definition row_values {F}kind(s:state 64 F):=match kind with CodeRow=>exists c len,has_word s(strlit "code")c /\has_word s(strlit "code_len")len
| _=>exists payload,FLOOKUP(locals s)(strlit(match kind with BalanceRow=>"post_balance"|_=>"new_value"end))=Some payload /\shape_of payload=Comb[One;One;One;One] end.
End Qz1110.

Module Qz1111.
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
Import Qz110e Qz1085 Qz1086.
Import Qz110f Qz108e Qze6.
Import Qz31e Qz1110 Qz3b7 Qz32a Qz318 Qz31f Qz5ff Qz600.
Definition upsert_head(p:prog 64):=match p with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ f _ (Seq (Store _ _) (panLang.Return (Var Local k)))))))=>
bool_decide(f=strlit "lst_push") &&bool_decide(k=strlit "e")|_=>false end.
Definition upsert_name(f:funname):=bool_decide(f=strlit "lst_upsert_idx").
Example upsert_entry_checked:
forallb(declaration_origin upsert_head upsert_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent upsert_head(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example upsert_calls_checked:
List.Forall(fun p=>exists kind,p=row_update kind)(guest_sites(Qz3b7.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call).
Proof. assert(Sites:guest_sites(Qz3b7.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call=
[row_update StorageRow;row_update BalanceRow;row_update CodeRow])by(vm_compute;reflexivity).
rewrite Sites;constructor;[exists StorageRow;reflexivity|constructor;[exists BalanceRow;reflexivity|constructor;[exists CodeRow;reflexivity|constructor]]]. Qed.
End Qz1111.

Module Qz1112.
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
Import Qz110e Qz1085 Qz1086.
Import Qz110f Qz108e Qze6.
Import Qz31e Qz1110 Qz3b7 Qz32a Qz318 Qz31f Qz5ff Qz600.
Import Qz1111 Qz62d Qz10f5 Qz362.
Definition row_list_pointer {F}(kind:builder_row_kind)(s:state 64 F)l:=match kind with
|StorageRow=>has_word s(strlit "l")l
|BalanceRow=>exists ad,has_word s(strlit "ad")ad /\gas_cell s ad 16=panSem.Word l
|CodeRow=>exists ad,has_word s(strlit "ad")ad /\gas_cell s ad 32=panSem.Word l end.
Lemma row_list_source {F}kind(s:state 64 F)l:eval s(row_list kind)=Some(ValWord l) ->row_list_pointer kind s l.
Proof. destruct kind;intros E;[exact(local_field_pointer s _ 16 l E)|exact(local_field_pointer s _ 32 l E)|exact E]. Qed.
End Qz1112.

Module Qz1113.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Definition account_upsert(p:prog 64):=match p with
|DecCall _ _ f [panLang.Load _ _;_;_] _=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Definition account_binding(p:prog 64):=match p with
|DecCall k One f [Var Local x] _=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(x=strlit "addr")|_=>false end.
Example account_row_origins:
forallb(declaration_origin account_upsert(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent account_upsert account_binding)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma account_binding_shape p:account_binding p=true ->exists tail,p=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]tail.
Proof.
destruct p;try discriminate;match goal with |-context[DecCall ?k ?sh ?f ?args ?tail]=>destruct sh,args as[|a rest];try discriminate;destruct rest;try discriminate;destruct a;try discriminate end.
all:match goal with |-context[Var ?vk _]=>destruct vk;try discriminate end.
cbn [account_binding];intro E;repeat rewrite Bool.andb_true_iff in E;destruct E as((K & Name) & X);apply bool_decide_spec in K,Name,X;subst;eauto.
Qed.
Lemma account_row_entry {F} root(start caller:state 64 F) q:
code start=guest_table ->excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true ->account_upsert root=false ->
reached root start q caller ->account_upsert q=true ->
exists en fin ptr,reached root start(function_body guestFn_bal_ensure_account)en /\
evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ptr)),fin) /\
has_word caller(strlit "ad")ptr /\state_frame caller=state_frame fin.
Proof.
intros C Safe Off At Mark;destruct account_row_origins as(D & Parents).
destruct(reached_incoming account_upsert account_binding (fun _=>false) D Parents root start caller q C Safe Off At Mark)
as(p & u & Visit & Edge & [Parent|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct(account_binding_shape p Parent)as(tail & ->).
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
all:match goal with Enter:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof Enter as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ RetShape|discriminate Look] end.
- discriminate Mark.
- destruct val as[[ptr]| |];try discriminate RetShape.
eexists _,_,_;split;[eapply reached_child;[exact Visit|eapply bound_run;eassumption]|split;[eassumption|split;[apply bind_same|reflexivity]]].
Qed.
End Qz1113.

Module Qz1114.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5ff Qz3ad Qz31b Qz4f Qze3.
Import Qz600 Qz632 Qz3.
Import Qz5fe Qz159 Qzfe4 Qz630.
Definition builder_list_observer(p:prog 64):=table_set_entry_observer p ||incorporation_factory p ||
match p with
|DecCall k _ f [Const n] _=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "alloc") &&(w2n n=?40)
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ _) (DecCall _ _ f _ _))))=>bool_decide(f=strlit "lst_push")
|_=>false end.
Example builder_list_observed:forallb(excluded_entry builder_list_observer Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1114.

Module Qz1115.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qz16 Qz1114 Qz189 Qz152.
Lemma installed_table_floor {F}(s:state 64 F) tab ks ns ord pos size stride cap (hp:word 64):
mapped s ->insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->sourceBase<=w2n hp.
Proof.
intros M ((TN & NO & _) & _ & _ & _ & _ & (Dom & _) & _) Bound.
rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;pose proof(ordinary_cell _ Dom);lia.
Qed.
Lemma builder_root_floor {F}(s:state 64 F)tab hp:mapped s ->builder_accounts_layout s tab hp ->sourceBase<=w2n hp.
Proof.
intros M [(ks & ns & ord & half & Layout & _ & _ & _ & _ & _ & _ & End & _)|
(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _ & _ & _ & _ & _ & _ & End)];
eapply installed_table_floor;eassumption.
Qed.
End Qz1115.

Module Qz1116.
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
Import Qz2ac Qz1103 Qz1107 Qz1102 Qz1108 Qz1e Qz662 Qz670.
Import Qz1104.
Theorem fill_resident_account_root {F}(start s t:state 64 F)ad tab1 accounts rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values t accounts (resident_account_lists t (with_builder_region residents ad end_fields)) /\resident_account_lists t (with_builder_region residents ad end_fields) ad /\builder_segments_agree s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(ensure_account_publish_frame s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(publish_table_key caller fin rv (proj1 Mc) Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(reached_keeps_key _ _ Entries _ _ _ _ (proj1 Ms) Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(extend_builder_index s caller ad stop accounts 20 24 3 segments (fun u=>resident_account_lists u residents) In ltac:(lia) Dom (reached_byte_order _ _ _ _ At) eq_refl (or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own))) Before)as Index.
pose proof(account_region_owns_resident_lists caller (n2w 0) ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop segments residents (New (n2w 0) ltac:(right;change(w2n(n2w 0:word 64))with 0;lia)) ltac:(lia) L1 D1 L2 D2 L3 (proj1 D3))as Member.
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,with_builder_region segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len [B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(publish_account_property_frame caller fin ad stop accounts key rv (fun u=>resident_account_lists u(with_builder_region residents ad stop)) (with_builder_region segments ad stop) Mc Hc
(account_publish_alignment start caller stop M Base (reached_trans _ _ _ _ _ _ Enter At) Hc) (proj2 D3) Floor AdC Tc Key (resident_builder_index_extend caller stop accounts _ residents ad stop Index) Member Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell]) Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
split;[exact Result|exists stop,hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad stop)(fun u=>resident_account_lists u(with_builder_region residents ad stop)) /\outer_values(state_frame t)accounts (resident_account_lists(state_frame t)(with_builder_region residents ad stop)) /\resident_account_lists(state_frame t)(with_builder_region residents ad stop)ad /\builder_segments_agree s (state_frame t) segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qz1116.

Module Qz1117.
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
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->builder_index s hp tab size stride segments owns ->builder_index t hp tab size stride segments owns.
Proof. destruct s,t;cbn [panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qz1116 Qz1104.
Theorem allocate_resident_account {F}(start s t:state 64 F)ad accounts key rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values t accounts (resident_account_lists t(with_builder_region residents ad end_fields)) /\resident_account_lists t(with_builder_region residents ad end_fields)ad /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
destruct(fill_resident_account_root start entry fin ad tab1 accounts rv segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun u=>resident_account_lists u residents) Mem Dom Endian In) Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & Ptr & Align & Size & Room & Next & Values & Resident & Kept).
split;[exact Result|exists end_fields,hp;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun u=>resident_account_lists u(with_builder_region residents ad end_fields)) /\outer_values(state_frame t)accounts (resident_account_lists(state_frame t)(with_builder_region residents ad end_fields)) /\resident_account_lists(state_frame t)(with_builder_region residents ad end_fields)ad /\builder_segments_agree s (state_frame t) segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qz1117.

Module Qz1118.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qzbfc Qze7.
Theorem account_lookup_paths {F}(s t:state 64 F)accounts key ptr (owns:word 64->Prop):
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
outer_values s accounts owns ->evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
(owns ptr /\state_frame t=state_frame s) \/exists entry fin,
reached(function_body guestFn_bal_ensure_account)s ensure_allocate entry /\evaluate(ensure_allocate,entry)=(Some(panSem.Return(ValWord ptr)),fin) /\
state_frame entry=state_frame s /\has_word entry(strlit "addr")key /\state_frame t=state_frame fin.
Proof.
intros M Table Key Owned Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (function_body guestFn_bal_ensure_account)s) Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(ensure_allocate,entry)=(Some(panSem.Return(ValWord ptr)),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
change (match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry) with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(ensure_allocate,mid)end=(Some(panSem.Return(ValWord ptr)),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct (_<=?_)in Tail;inversion Tail;subst.
split;[exact(outer_hit_owned get z accounts key ptr owns (proj1 M) eq_refl eq_refl Owned Call)|rewrite Exit;exact Fr].
Qed.
End Qz1118.

Module Qz1119.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qz16 Qz1114 Qz189 Qz152.
Import Qz1102 Qz10fd Qz68f Qz691.
Theorem builder_index_values {F}(s:state 64 F)hp tab size stride segments owns:
builder_index s hp tab size stride segments owns ->builder_table_layout s tab hp size stride /\outer_values s tab (owns s).
Proof.
intros[Empty|(Live & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Header & Root & Min & Ak & An & Ao & End & _).
split;[left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]];intros b len Bad;contradiction|left;exact Root].
- split.
+ right;destruct Live as(ks & ns & ord & half & pos & next & _ & Rest);exists ks,ns,ord,half,pos,next;split;[exact I|exact Rest].
+ eapply live_outer_values;[exact Live|eapply terminal_table_mono;[|exact Rows]].
intros v H;exact(H s (fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma table_address_floor {F}(s:state 64 F)hp tab size stride:mapped s ->builder_table_layout s tab hp size stride ->sourceBase<=w2n tab.
Proof.
intros M [(ks & ns & ord & half & Layout & _)|(ks & ns & ord & half & pos & next & _ & ((Layout & _) & _) & _)];
destruct Layout as(_ & _ & _ & _ & _ & (Dom & _) & _);rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;exact(proj1(ordinary_cell _ Dom)).
Qed.
End Qz1119.

Module Qz111a.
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
Theorem ensure_resident_account_frame {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun u=>resident_account_lists u resident') /\resident_account_lists t resident' ptr /\
builder_segments_agree s t segments /\(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=with_builder_region residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) In)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
destruct(account_lookup_paths s t accounts key ptr (resident_account_lists s residents) Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,residents;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Fr;exact In|split;[change(resident_account_lists(state_frame t) residents ptr);rewrite Fr;exact Member|split;[intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity|left;reflexivity]]].
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun u=>resident_account_lists u residents))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Pre;exact In).
destruct(allocate_resident_account start entry fin hp accounts key (ValWord ptr) segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Bounds Query Fit Tail)
as(Result & end_fields & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(with_builder_region residents hp end_fields);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun u=>resident_account_lists u(with_builder_region residents hp end_fields)));rewrite Exit;exact Next|split].
* change(resident_account_lists(state_frame t)(with_builder_region residents hp end_fields)hp);rewrite Exit;exact Member.
* split.
-- intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
-- right;exists end_fields;split;[lia|reflexivity].
Qed.

Theorem ensure_resident_account {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun u=>resident_account_lists u resident') /\resident_account_lists t resident' ptr /\
(resident'=residents \/ exists stop,w2n hp+40<=w2n stop<=w2n next /\resident'=with_builder_region residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
destruct(ensure_resident_account_frame start s t hp accounts key ptr segments residents M B Enter H Al High Older Table Key In Bounds Query Fit Run)
as(next & more & regions & Ptr & A & Grow & Ext & Sized & Index & Lists & Kept & Shape).
exists next,more,regions;exact(conj Ptr(conj A(conj Grow(conj Ext(conj Sized(conj Index(conj Lists Shape))))))).
Qed.
End Qz111a.

Module Qz111b.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qzbfc Qze7.
Theorem account_setup_paths {F}(s t:state 64 F)accounts key rv:
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
state_frame t=state_frame s \/exists entry fin,
reached(function_body guestFn_bal_ensure_account)s ensure_allocate entry /\evaluate(ensure_allocate,entry)=(Some(panSem.Return rv),fin) /\
state_frame entry=state_frame s /\has_word entry(strlit "addr")key /\state_frame t=state_frame fin.
Proof.
intros M Table Key Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (function_body guestFn_bal_ensure_account)s) Run)
as(vs & b & ls & rt & val & z & u & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_ => set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[Missing|(st & v & Site & Read & Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(ensure_allocate,entry)=(Some(panSem.Return rv),u))in Tail.
exists entry,u;split.
+ eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn [evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ split;[exact Tail|split;[exact Fr|split;[unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_ => set(entry:=en)in * end.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
change (match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry) with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(ensure_allocate,mid)end=(Some(panSem.Return rv),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn [evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct (_<=?_)in Tail;inversion Tail;subst.
rewrite Exit;exact Fr.
Qed.
End Qz111b.

Module Qz111c.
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
Import Qz111a Qz1113 Qz318 Qz31f Qz378 Qz1045.
Definition resident_directory_entry {F}(en:state 64 F) frame :=
exists hp accounts key segments residents,
heap_ptr_at en hp /\ aligned 3 hp /\ w2n hp<=w2n heap_limit /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ has_word en(strlit "addr")key /\
builder_index en hp accounts 20 24 segments(fun u=>resident_account_lists u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->Qz1045.outside_bytes x b len).
Theorem resident_account_row_layout {F} root(start before caller:state 64 F) q frame ad off width l:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root before ->
excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true ->account_upsert root=false ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
reached root before q caller ->account_upsert q=true ->has_word caller(strlit "ad")ad ->
(off=16 /\width=40 \/ off=32 /\width=24) ->gas_cell caller ad off=Word l ->
exists hp data n cap,heap_ptr_at caller hp /\w2n l+24<=w2n data /\builder_list_layout caller l data hp n cap width frame.
Proof.
intros M B Enter Safe Outside Directory At Mark Ad Field Slot.
destruct(account_row_entry root before caller q (proj1(path_mapped _ _ _ _ M Enter)) Safe Outside At Mark)
as(en & fin & ptr & Here & Run & Local & Eq).
unfold has_word in Ad,Local;rewrite Ad in Local;injection Local as <-.
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(ensure_resident_account start en fin hp accounts key ad segments residents M B (reached_trans _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & Ptr & Align & Room & Ext & Sized & Index & Lists & G).
assert(Post:resident_account_lists caller regions ad)by(change(resident_account_lists(state_frame caller)regions ad);rewrite Eq;exact Lists).
assert(One:resident_account_list caller regions ad off width)by(destruct Post as(Bal & Nonce & Code);destruct Field as[(-> & ->)|(-> & ->)];assumption).
destruct(resident_list_at_use caller regions ad off width l next frame One Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists next,data,n,cap;split;[change(heap_ptr_at(state_frame caller)next);rewrite Eq;exact Ptr|auto].
Qed.
End Qz111c.

Module Qz111d.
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
Import Qz111a Qz1113 Qz318 Qz31f Qz378 Qz1045.
Import Qz111b Qz111c.
Definition framed_directory_entry {F}(en:state 64 F) frame :=
exists hp accounts key segments residents,
heap_ptr_at en hp /\ aligned 3 hp /\ w2n hp<=w2n heap_limit /\ 96<=w2n hp /\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ has_word en(strlit "addr")key /\
builder_index en hp accounts 20 24 segments(fun u=>resident_account_lists u residents) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64 /\
owned_below frame hp /\(forall x,cells frame x ->forall b len,residents b len ->Qz1045.outside_bytes x b len) /\(forall x,cells frame x ->exists b len,segments b len /\contained_word b len x).
Lemma framed_directory_readable {F}(en:state 64 F) frame:framed_directory_entry en frame ->resident_directory_entry en frame.
Proof.
intros(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage).
exists hp,accounts,key,segments,residents;exact(conj H(conj A(conj Hi(conj Lo(conj Table(conj Key(conj I(conj Bounds(conj Query(conj Fit(conj Bound Away))))))))))).
Qed.
Theorem account_setup_frame {F}(start s t:state 64 F)frame rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
framed_directory_entry s frame ->evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M B Enter (hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away & Coverage) Run a Own.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_setup_paths s t accounts key rv Ms Table Key Run)as[Fr|(entry & fin & At & Tail & Pre & K & Exit)].
- change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- destruct(builder_index_values s hp accounts 20 24 segments (fun u=>resident_account_lists u residents) I)as(Layout & Values).
pose proof(table_address_floor s hp accounts 20 24 Ms Layout)as Base.
pose proof(builder_root_floor s accounts hp Ms Layout)as Low.
assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun u=>resident_account_lists u residents))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun u=>resident_account_lists u residents));rewrite Pre;exact I).
destruct(allocate_resident_account start entry fin hp accounts key rv segments residents M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low Hi) Lo Te Base K Ie Bounds Query Fit Tail)
as(_ & last & next & Ptr & Align & Size & Room & Next & Rows & Member & Kept).
destruct(Coverage a Own)as(b & len & Seg & Cell);change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qz111d.

Module Qz111e.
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
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63 Qzd64.
Import Qzd5a Qzcb7.
Import Qze78 Qz10e3 Qz10e4 Qz10e8 Qz10e1 Qz10e0 Qze50 Qz107e.
Import Qz10e9 Qz110b Qz1103 Qz1104 Qz1102 Qz111d Qz670.
Definition resident_directory_state {F}(s:state 64 F)hp tab segments regions:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
builder_index s hp tab 20 24 segments(fun u=>resident_account_lists u regions) /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall b len,regions b len ->w2n b+len<=w2n hp).


Example fresh_keeps_directory:
forallb(Qz17c.entry_ok (strlit "bal_accounts") fresh_index_routines)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") fresh_index_routines Qz8c7.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz111e.

Module Qz111f.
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
Definition list_zones:=word 64->account_list_kind->word 64->N->Prop.
Definition catalog_regions (records:word 64->Prop)(zones:list_zones)b len:=exists ad k,records ad /\zones ad k b len.
Record account_list_catalog {F}(s:state 64 F)(hp:word 64)(segments:word 64->N->Prop)(records:word 64->Prop)(zones:list_zones):Prop:={
catalog_lists:forall ad,records ad ->forall k,resident_account_list s(zones ad k)ad(account_list_offset k)(account_list_width k);
catalog_records:forall ad,records ad ->covers_list_region segments ad 40;
catalog_coverage:forall ad k b len,records ad ->zones ad k b len ->covers_list_region segments b len;
catalog_record_apart:forall ad peer k b len,records ad ->records peer ->zones peer k b len ->segment_apart ad 40 b len;
catalog_lists_apart:forall ad peer k j,records ad ->records peer ->(ad<>peer \/k<>j) ->forall b len q size,zones ad k b len ->zones peer j q size ->segment_apart b len q size;
catalog_limit:forall ad k b len,records ad ->zones ad k b len ->w2n b+len<=w2n hp
}.
Lemma resident_list_enlarge {F}(s:state 64 F)(small large:word 64->N->Prop)ad off width:
(forall b len,small b len ->large b len) ->resident_account_list s small ad off width ->resident_account_list s large ad off width.
Proof.
intros Grow(l & d & n & cap & Fld & W & Used & Cap & Width & Order & Before & Span & (b & len & R & L & H) & (q & size & A & L' & H')).
exists l,d,n,cap;split;[exact Fld|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,len;exact(conj(Grow b len R)(conj L H)).
- exists q,size;exact(conj(Grow q size A)(conj L' H')).
Qed.
Theorem catalog_directory_state {F}(s:state 64 F)hp tab segments records zones:
heap_ptr_at s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->88<=w2n tab ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
builder_index s hp tab 20 24 segments(fun _ ad=>records ad) ->account_list_catalog s hp segments records zones ->
resident_directory_state s hp tab segments(catalog_regions records zones).
Proof.
intros H Name Base Bounds I [Lists RowCover Cover SeparatedRanges Pairs Limit].
split;[exact H|split;[exact Name|split;[exact Base|split;[|split;[exact Bounds|intros b len(ad & k & A & R);exact(Limit ad k b len A R)]]]]].
destruct I as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(terminal_table_mono s tab _ _ _ _ Values);intros ad Known u Same.
assert(A:records ad)by(exact(Known s ltac:(unfold builder_segments_agree;intros;reflexivity))).
assert(All:forall k,resident_account_list u(catalog_regions records zones)ad(account_list_offset k)(account_list_width k)).
{ intros k;apply(resident_list_enlarge u (zones ad k) _ ad _ _);[intros b len R;exists ad,k;auto|].
refine(resident_list_reads_frame s u _ ad k (Lists ad A k) _).
intros x [->|(b & len & R & Cell)].
- destruct(RowCover ad A)as(b & len & R & L & Upper);apply(Same b len _ R).
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);specialize(Bounds b len R);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct(Cover ad k b len A R)as(q & size & S & L & U);apply(Same q size x S);unfold contained_word in *;lia. }
exact(conj(All BalanceList)(conj(All NonceList)(All CodeList))).
Qed.
Definition catalog_directory {F}(s:state 64 F)hp tab segments records zones:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab /\
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
builder_index s hp tab 20 24 segments(fun _ ad=>records ad) /\account_list_catalog s hp segments records zones.
Lemma catalog_directory_resident {F}(s:state 64 F)hp tab segments records zones:
catalog_directory s hp tab segments records zones ->resident_directory_state s hp tab segments(catalog_regions records zones).
Proof. intros(H & Name & Low & B & Index & Lists);exact(catalog_directory_state s hp tab segments records zones H Name Low B Index Lists). Qed.
Import Qz110b.
End Qz111f.

Module Qz1120.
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
Lemma catalog_read_segment {F}(s:state 64 F)hp segments records zones ad k x:
account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->records ad ->account_list_reads ad k(zones ad k)x ->
exists b len,segments b len /\contained_word b len x.
Proof.
intros [_ R C _ _ _] Bounds A [->|(b & len & In & Cell)].
- destruct(R ad A)as(b & len & S & L & H);exists b,len;split;[exact S|].
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);specialize(Bounds b len S);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct(C ad k b len A In)as(q & n & S & Lo & Hi);exists q,n;split;[exact S|unfold contained_word in *;lia].
Qed.
Theorem catalog_frame {F}(s t:state 64 F)hp (stop:word 64) segments (more:word 64->N->Prop) records zones:
account_list_catalog s hp segments records zones ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
builder_segments_agree s t segments ->account_list_catalog t stop more records zones.
Proof.
intros Catalog Grow Bounds Extend Keep.
destruct Catalog as[Lists R C Apart Pairs Limit].
assert(Cover:forall b len,covers_list_region segments b len ->covers_list_region more b len)by(intros b len(q & size & S & L & H);exists q,size;auto).
constructor.
- intros ad A k;refine(resident_list_reads_frame s t (zones ad k) ad k (Lists ad A k) _).
intros x X;destruct(catalog_read_segment s hp segments records zones ad k x ltac:(constructor;assumption) Bounds A X)as(b & len & S & Cell);exact(Keep b len x S Cell).
- intros;apply Cover,R;assumption.
- intros;apply Cover;eapply C;eassumption.
- exact Apart.
- exact Pairs.
- intros ad k b len A B;specialize(Limit ad k b len A B);lia.
Qed.
End Qz1120.

Module Qz1121.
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
Theorem catalog_sibling_layout {F}(s:state 64 F)hp segments records zones ad peer k j l:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->
let frame:=sender_snapshot(account_list_reads peer j(zones peer j))(memory s) in
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap(account_list_width k)frame.
Proof.
intros Cat Bounds A P Dist Slot frame;pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
apply(resident_list_at_use s (zones ad k) ad (account_list_offset k)(account_list_width k)l hp frame (Lists ad A k) Slot).
- intros x Read;destruct(catalog_read_segment s hp segments records zones peer j x Cat Bounds P Read)as(b & len & R & C);specialize(Bounds b len R);unfold contained_word in C;lia.
- intros x Read b len R;change(account_list_reads peer j(zones peer j)x)in Read.
destruct Read as[->|(q & size & S & C)].
+ destruct(Rows peer P)as(q & size & Seg & L & H);specialize(Bounds q size Seg).
pose proof(Apart peer ad k b len P A R)as D;assert(O:account_list_offset j<=32)by(destruct j;cbn;lia).
unfold Qz1045.outside_bytes;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct D;[left|right];lia.
+ pose proof(Pairs ad peer k j A P Dist b len q size R S)as D;unfold contained_word in C;unfold Qz1045.outside_bytes;destruct D;[right|left];lia.
Qed.
End Qz1121.

Module Qz1122.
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
Import Qz110e Qz1085 Qz1086.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
Import Qz1048.
Theorem written_builder_row_frame {F}(s t:state 64 F)width arg body l data hp count cap frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s arg=Some(ValWord l) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
(forall (writer fin:state 64 F) ptr,has_word writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n heap_limit ->evaluate(body,writer)=(Some(panSem.Return rv),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(indexed_row_tail width arg body,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id Layout Writer Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[arg;Const(n2w width);loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_upsert_slot entry z l data hp count cap width frame idx slot M H High eq_refl eq_refl eq_refl Layout Call)
as(ptr & -> & Fit & Fr).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
intros a Owned;destruct(Fr a Owned)as(Away & SameCell).
change(memory fin a=memory s a);rewrite(Writer writer fin ptr (bind_same _ _ _) Same Fit Tail a Away);exact SameCell.
Qed.
Import Qz1110 Qz1086 Qz1085 Qz108e.
Theorem concrete_builder_row_frame {F}kind(s t:state 64 F)l data hp count cap frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
builder_list_layout s l data hp count cap (row_width kind) frame ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High Arg Id V Layout Run.
refine(written_builder_row_frame s t _ _ _ l data hp count cap frame idx rv M H High Arg Id Layout _ Run).
intros writer fin ptr E Same Fit Write;destruct kind.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "post_balance") payload rv E);try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(write_code_entry writer fin ptr c len rv E);try assumption;unfold has_word;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "new_value") payload rv E);try assumption;rewrite Same by discriminate;exact V.
Qed.
End Qz1122.

Module Qz1123.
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
Theorem catalog_row_sibling {F}kind(s t:state 64 F)hp segments records zones ad peer k j l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A P Dist Slot W M H High Arg Id V Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(data & n & cap & Before & Layout).
rewrite <- W in Layout.
pose proof(concrete_builder_row_frame kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
refine(resident_list_reads_frame s t (zones peer j) peer j _ Keep);destruct Cat as [Lists Rows Cover Apart Pairs Limit];exact(Lists peer P j).
Qed.
End Qz1123.

Module Qz1124.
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
Definition replace_list_zones (zones:list_zones)(ad:word 64) k (updated:word 64->N->Prop):list_zones:=
fun p j=>if decide(p=ad /\j=k) then updated else zones p j.
Theorem catalog_update_list {F}(s t:state 64 F)hp (stop:word 64) segments (more:word 64->N->Prop) records zones ad k (updated:word 64->N->Prop):
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->(forall b len,segments b len ->more b len) ->
(forall b len,updated b len ->zones ad k b len \/(w2n hp<=w2n b /\w2n b+len<=w2n stop /\covers_list_region more b len)) ->
resident_account_list t updated ad(account_list_offset k)(account_list_width k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->resident_account_list t(zones p j)p(account_list_offset j)(account_list_width j)) ->
account_list_catalog t stop more records (replace_list_zones zones ad k updated).
Proof.
intros [Lists Rows Cover Apart Pairs Limit] A Grow Bounds Ext Shape Live Other.
assert(RecLow:forall p,records p ->w2n p+40<=w2n hp)by(intros p R;destruct(Rows p R)as(b & n & B & L & H);specialize(Bounds b n B);lia).
assert(Inc:forall b n,covers_list_region segments b n ->covers_list_region more b n)by(intros b n(q & z & Q & L & H);exists q,z;auto).
assert(Dist:forall (p:word 64)(j:account_list_kind),~(p=ad /\j=k) ->ad<>p \/k<>j)by(intros p j N;destruct(decide(ad=p))as[->|D];[right;intro E;apply N;split;congruence|left;exact D]).
constructor.
- intros p P j;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];[exact Live|apply Other;auto].
- intros;apply Inc,Rows;assumption.
- intros p j b n P;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(_ & _ & C)];[apply Inc;exact(Cover ad k b n A Old)|exact C].
+ apply Inc;exact(Cover p j b n P S).
- intros p q j b n P Q;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[Old|(L & H & C)];[exact(Apart p ad k b n P A Old)|left;specialize(RecLow p P);lia].
+ exact(Apart p q j b n P Q S).
- intros p q i j P Q D b n c z;unfold replace_list_zones;destruct(decide(p=ad /\i=k))as[(-> & ->)|N],(decide(q=ad /\j=k))as[(-> & ->)|N'];intros X Y.
+ destruct D;congruence.
+ destruct(Shape b n X)as[B|(L & H & C)];[exact(Pairs ad q k j A Q D b n c z B Y)|right;pose proof(Limit q j c z Q Y);lia].
+ destruct(Shape c z Y)as[B|(L & H & C)];[exact(Pairs p ad i k P A D b n c z X B)|left;pose proof(Limit p i b n P X);lia].
+ exact(Pairs p q i j P Q D b n c z X Y).
- intros p j b n P;unfold replace_list_zones;destruct(decide _)as[(-> & ->)|N];intro S.
+ destruct(Shape b n S)as[B|(_ & H & _)];[pose proof(Limit ad k b n A B);lia|exact H].
+ pose proof(Limit p j b n P S);lia.
Qed.
End Qz1124.

Module Qz1125.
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
Import Qz1124.
Theorem catalog_finish_write {F}(s t:state 64 F)hp (stop:word 64) segments records zones ad k updated:
account_list_catalog s hp segments records zones ->records ad ->w2n hp<=w2n stop ->
(forall b len,segments b len ->w2n b+len<=w2n hp) ->
((updated=zones ad k /\stop=hp) \/(updated=with_builder_region(zones ad k)hp stop /\w2n hp+24<=w2n stop)) ->
resident_account_list t updated ad(account_list_offset k)(account_list_width k) ->
(forall p j,records p ->(ad<>p \/k<>j) ->resident_account_list t(zones p j)p(account_list_offset j)(account_list_width j)) ->
exists more,(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\
account_list_catalog t stop more records (replace_list_zones zones ad k updated).
Proof.
intros Cat A G B [(-> & ->)|(-> & Size)] Live Other.
- exists segments;split;[left;reflexivity|].
eapply catalog_update_list;[exact Cat|exact A|lia|exact B|auto|intros;left;assumption|exact Live|exact Other].
- exists(with_builder_region segments hp stop);split;[right;auto|].
eapply catalog_update_list;[exact Cat|exact A|exact G|exact B|intros;left;assumption| |exact Live|exact Other].
intros b len [S|(-> & ->)];[left;exact S|right;split;[lia|split;[lia|]]].
exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qz1125.

Module Qz1126.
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
Import Qz1104.
Lemma resident_slot_at_update {F}(s:state 64 F)regions ad off width l hp:
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
exists d n cap,w2n ad+40<=w2n l /\w2n l+24<=w2n d /\w2n d+cap*width<=w2n hp /\covers_list_region regions l 24 /\covers_list_region regions d(cap*width) /\
builder_list_layout s l d hp n cap width(word_points_to(ad+n2w off)%w(Word l)).
Proof.
intros(l' & d & n & cap & Slot & Words & Count & Cap & Width & Order & Before & Span & Head & Buf) Read FieldOff Regions.
rewrite Read in Slot;injection Slot as <-.
assert(Old:w2n d+cap*width<=w2n hp)by(destruct Buf as(b & len & R & _ & End);specialize(Regions b len R);lia).
set(a:=(ad+n2w off)%w);set(frame:=word_points_to a(Word l)).
assert(A:w2n a=w2n ad+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt l);lia).
assert(Layout:builder_list_layout s l d hp n cap width frame).
{ split;[exact Words|split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]].
intros x Own;change(x=a)in Own;subst x;split;[lia|split;[left;lia|]];intros i J Eq;apply(f_equal w2n)in Eq.
change(w2n a=w2n(l+n2w i)%w)in Eq;assert(Small:i<=16)by(destruct J as[<-|[<-|[<-|[]]]];lia).
rewrite(frame_slot_offset l i)in Eq by(pose proof(w2n_lt d);lia);lia. }
exists d,n,cap;exact(conj Order(conj Before(conj Old(conj Head(conj Buf Layout))))).
Qed.
End Qz1126.

Module Qz1127.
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
Import Qz103f Qz1c.
Import Qz17c Qze78.
Definition growth_copy_names:=Eval vm_compute in call_closure 5000 [] [strlit "memcpy"].
Definition growth_copy_call f:=existsb(fun k=>bool_decide(k=f))growth_copy_names.
Example growth_copy_heap_closed:forallb(Qz17c.entry_ok (strlit "heap_ptr")growth_copy_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem list_growth_frontier {F}(s t:state 64 F)hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
evaluate(list_growth,s)=(None,t) ->
heap_ptr_at t(heap_next hp(n2w(width*count*2))) /\w2n hp+width*count*2<=w2n(heap_next hp(n2w(width*count*2)))<=w2n heap_limit.
Proof.
intros M H High Fit Es Cap Run;cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M H High A Run)as(b & fin & Mb & Lb & Mem & Ptr & Room & Lim & Tail & Mt & G & _);
unfold heap_ptr_at;rewrite G,(run_keeps_key _ _ growth_copy_heap_closed (tail,b) (proj1 Mb) eq_refl _ _ Tail);rewrite w2n_n2w,N.mod_small in Room by exact Fit;auto end.
Qed.
End Qz1127.

Module Qz1128.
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
Import Qz1127 Qz17c.
Theorem pushed_list_frontier {F}(s t:state 64 F)l hp count cap width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->cap<dimword 64 ->count<=cap ->width*cap*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->gas_cell s l 8=Word(n2w count) ->gas_cell s l 16=Word(n2w cap) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let stop:=if spare then hp else heap_next hp(n2w(width*cap*2)) in
heap_ptr_at t stop /\w2n hp+(if spare then 0 else width*cap*2)<=w2n stop<=w2n heap_limit.
Proof.
intros M H Lim Fit Counts Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(c:=n2w cap:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")c /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
assert(Mg:mapped g)by(eapply mapped_preserved;[exact Guard|exact M]).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(GuardTest:(n<+c)%w=(count<?cap))by(unfold n,c;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity).
rewrite GuardTest in Guard;cbn zeta.
lazymatch type of Tail with evaluate(?p,g)=_=>assert(HeapTail:forall stop,heap_ptr_at g stop ->heap_ptr_at last stop)
by(intros stop P;unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,g) (proj1 Mg) eq_refl _ _ Tail);exact P) end.
destruct(count<?cap)eqn:Spare;cbn iota in Guard.
- change(evaluate(Skip,entry)=(None,g))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
split;[apply HeapTail;exact H|lia].
- apply N.ltb_ge in Spare;assert(count=cap)by lia;subst count.
destruct(list_growth_frontier entry g hp cap width M H Lim Room Se Ce Guard)as(P & Span);split;[apply HeapTail;exact P|exact Span].
Qed.
End Qz1128.

Module Qz1129.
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
Import Qz110c Qz1047.
Import Qz1128 Qz1127 Qz17c.
Definition pushed_end (hp:word 64)(count cap width:N):=if count<?cap then hp else heap_next hp(n2w(width*cap*2)).
Theorem appended_index_frontier {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
heap_ptr_at t(pushed_end hp count cap width) /\w2n hp+(if count<?cap then 0 else width*cap*2)<=w2n(pushed_end hp count cap width)<=w2n heap_limit.
Proof.
intros M H High L W ((D & Nn & K) & Count & Cap & Width & Span & Apart) E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
destruct(pushed_list_frontier entry z l hp count cap width slot M H High (proj1 Fit) Count (proj2 Fit) eq_refl eq_refl Nn K Call)as(Ptr & Room).
split;[|exact Room];change(heap_ptr_at last(pushed_end hp count cap width)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,en) (proj1(mapped_preserved _ _ _ _ Call M)) eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qz1129.

Module Qz112a.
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
Import Qz1047 Qz88a.
Import Qz110d.
Import Qz1129.
Theorem upsert_storage_extent {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n data+cap*width<=w2n hp ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists stop base used slots,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\w2n l+24<=w2n base /\w2n base+slots*width<=w2n stop /\
((base=data /\slots=cap /\stop=hp) \/(base=hp /\slots=cap*2 /\stop=heap_next hp(n2w(width*cap*2)))) /\
(used=count \/used=count+1) /\builder_list_layout t l base stop used slots width frame.
Proof.
intros M H High L W Id BelowL OldSpan Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
exists hp,data,count,cap;split;[change(heap_ptr_at(state_frame z)hp);rewrite Fr;exact H|split;[lia|split;[exact BelowL|split;[exact OldSpan|split;[left;auto|split;[now left|]]]]]].
change(builder_list_layout(state_frame z)l data hp count cap width frame);rewrite Fr;exact Layout.
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
pose proof(mapped_preserved _ _ _ _ R M)as Mq.
destruct(appended_index_layout q z l data hp count cap width frame idx rv Mq Hq High Lq Wq Iq BelowL ltac:(nia) Aq Final)as(_ & Below & Post).
destruct(appended_index_frontier q z l data hp count cap width frame rv Mq Hq High Lq Wq Aq Final)as(Ptr & Room).
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,data,(count+1),cap;split;[exact Ptr|split;[lia|split;[exact Below|split;[exact OldSpan|split;[left;auto|split;[now right|exact(Post hp(N.le_refl _))]]]]]].
+ exists(heap_next hp(n2w(width*cap*2))),hp,(count+1),(cap*2);split;[exact Ptr|split;[nia|split;[exact Below|split;[nia|split;[right;auto|split;[now right|apply Post;nia]]]]]].
Qed.
End Qz112a.

Module Qz112b.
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
Import Qz1104 Qz1126 Qz110e Qz112a Qz1048.
Theorem resident_list_upsert {F}(s t:state 64 F)regions ad off width l hp idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr stop more,rv=ValWord ptr /\w2n l+24<=w2n ptr /\w2n ptr+width<=w2n heap_limit /\gas_cell t ad off=Word l /\heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+2*width<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\resident_account_list t more ad off width.
Proof.
intros M H High L W I Resident Read FieldOff Regions Run.
destruct(resident_slot_at_update s regions ad off width l hp Resident Read FieldOff Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=word_points_to a(Word l))in *.
destruct(builder_upsert_slot s t l d hp n cap width frame idx rv M H High L W I Layout Run)as(ptr & Rv & End & Keep).
assert(Value:gas_cell t ad off=Word l)by(change(memory t a=Word l);rewrite(proj2(Keep a eq_refl));exact Read).
destruct(builder_upsert_layout s t l d hp n cap width frame idx rv M H High L W I Before ltac:(pose proof(proj1(proj2 Layout));nia) Layout Run)
as(p & base0 & used0 & cap0 & Rv' & Lower & Start & _);rewrite Rv in Rv';injection Rv' as <-.
assert(Above:w2n l+24<=w2n ptr)by lia.
destruct(upsert_storage_extent s t l d hp n cap width frame idx rv M H High L W I Before Old Layout Run)
as(stop & base & used & slots & Ptr & Grow & Below & Fit & Shape & Change & Layout').
destruct Layout' as(Words' & Count' & Cap' & Width' & Span' & _).
destruct Shape as[(-> & -> & ->)|(-> & -> & Size)].
- exists ptr,hp,regions;split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[left;auto|split;[exact Regions|]]]].
exists l,d,used,cap;auto 12.
- exists ptr,stop,(with_builder_region regions hp stop);split;[exact Rv|split;[exact Above|split;[exact End|split;[exact Value|]]]];split;[exact Ptr|split;[exact Grow|split;[right;split;[reflexivity|pose proof(proj1(proj2(proj2 Layout)));nia]|split]]].
+ intros b len [R|(-> & ->)];[specialize(Regions b len R)|];lia.
+ exists l,hp,used,(cap*2);split;[exact Value|split;[exact Words'|split;[exact Count'|split;[exact Cap'|split;[exact Width'|split;[exact Order|split;[exact Below|split;[exact Span'|split]]]]]]]].
* destruct Head as(b & len & R & Low & HeadEnd);exists b,len;split;[left;exact R|auto].
* exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qz112b.

Module Qz112c.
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
Import Qz110e Qz1085 Qz1086.
Import Qz1110 Qz110f Qz1104 Qz112b Qz17c Qz1127 Qz1103 Qz108e.
Theorem written_resident_account_row {F}kind(s t:state 64 F)regions ad off l hp idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
resident_account_list s regions ad off(row_width kind) ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\gas_cell t ad off=Word l /\resident_account_list t more ad off(row_width kind).
Proof.
intros M H High Arg Id V Resident Cell Off Regions Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & slot & z & fin & Args & Look & Call & Tail & ->).
change(extra.OPT_MMAP(eval s)[row_list kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;rewrite Arg in Args;change(eval s(loc "idx"))with(FLOOKUP(locals s)(strlit "idx"))in Args;rewrite Id in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(resident_list_upsert entry z regions ad off (row_width kind) l hp idx slot M H High eq_refl eq_refl eq_refl Resident Cell Off Regions Call)
as(ptr & stop & more & -> & Lower & Fit & Field & Ptr & Grow & Shape & Bounded & Live).
lazymatch type of Tail with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(Same:forall k,k<>strlit "e" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ne;unfold writer;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Keep:forall a,outside_bytes a ptr(row_width kind) ->memory fin a=memory writer a).
{ destruct kind.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "post_balance") payload rv (bind_same _ _ _));try assumption;rewrite Same by discriminate;exact V.
- destruct V as(c & len & C & L);apply(write_code_entry writer fin ptr c len rv (bind_same _ _ _));try assumption;unfold has_word;rewrite Same by discriminate;assumption.
- destruct V as(payload & V & Ty);apply(store_u256_entry writer fin ptr (strlit "new_value") payload rv (bind_same _ _ _));try assumption;rewrite Same by discriminate;exact V. }
assert(Key:keeps_key(strlit "heap_ptr")growth_copy_call(row_fields kind)=true)by(destruct kind;reflexivity).
assert(P:heap_ptr_at fin stop)by(unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (_,writer) (proj1(mapped_preserved _ _ _ _ Call M)) Key _ _ Tail);exact Ptr).
destruct Live as(l' & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf);rewrite Field in Slot;injection Slot as <-.
assert(Ct:gas_cell fin ad off=Word l).
{ unfold gas_cell;rewrite Keep;[exact Field|left;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia]. }
assert(Header:forall i,i<=16 ->gas_cell fin l i=gas_cell z l i).
{ intros i Bound;unfold gas_cell;rewrite Keep;[reflexivity|left;rewrite frame_slot_offset by(pose proof(w2n_lt d);lia);lia]. }
exists stop,more;split;[exact P|split;[exact Grow|split;[destruct Shape as[S|(S & G)];[left;exact S|right;split;[exact S|destruct kind;cbn in G;lia]]|split;[exact Bounded|split;[exact Ct|]]]]].
exists l,d,n,cap;split;[exact Ct|split;[change(vector_words fin l d n cap);unfold vector_words;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
End Qz112c.

Module Qz112d.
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
Import Qz103e.
Theorem catalog_remove_sibling {F}(s t:state 64 F)hp segments records zones ad peer k j l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/k<>j) ->gas_cell s ad(account_list_offset k)=Word l ->
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A P Dist Slot C L W Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer k j l Cat Bounds A P Dist Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
refine(resident_list_reads_frame s t (zones peer j) peer j _ _).
- destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer P j).
- intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:account_list_width k+32<dimword 64 /\w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(builder_remove_list_frame s t l d n (account_list_width k) rv C L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End Qz112d.

Module Qz112e.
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
Import Qzd4 Qz8c Qz103e.
Theorem remove_match_count {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
gas_cell t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L P I Nn W Less Pos Small Fit E.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & Updated & _).
rewrite <-n2w_sub in Updated by lia;exact Updated.
Qed.
Theorem remove_loop_count {F}(l data:word 64)n width:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->gas_cell t l 8=match r with None=>gas_cell s l 8|_=>panSem.Word(n2w(n-1))end.
Proof.
intros Pos Small Fit i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;exact(remove_match_count (dec_clock s)u l data i n width _ C L P Id Nn W Lt Pos Small Fit Case).
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qz112e.

Module Qz112f.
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
Import Qz4f Qz159 Qzd4 Qz8c Qz103e Qz112e Qz1045 Qz1044 Qz378 Qz67.
Theorem builder_remove_occupancy {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
gas_cell t l 8=panSem.Word(n2w n) \/gas_cell t l 8=panSem.Word(n2w(n-1)).
Proof.
intros C L W D Nn Pos Small Fit E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->gas_cell u l 8=match r with None=>gas_cell s l 8|_=>panSem.Word(n2w(n-1))end).
{ intros q r Run Flow;apply(remove_loop_count l data n width Pos Small Fit 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;right;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;left;change(gas_cell q l 8=panSem.Word(n2w n));rewrite(H q _ R (or_introl eq_refl));exact Nn.
Qed.
Theorem removed_builder_layout {F}(s t:state 64 F)l data hp count cap width frame rv:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
w2n l+24<=w2n data ->builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
exists used,(used=count \/used=count-1) /\builder_list_layout t l data hp used cap width frame.
Proof.
intros C L W Below ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Small:width+32<dimword 64 /\w2n data+count*width<=dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
pose proof(builder_remove_list_frame s t l data count width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run)as Keep.
assert(Header:forall off,off=0 \/off=16 ->gas_cell t l off=gas_cell s l off).
{ intros off [->| ->];unfold gas_cell;apply Keep;try(intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate);left;rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
destruct(builder_remove_occupancy s t l data count width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run)as[H|H];
[exists count|exists(count-1)];split;try solve[auto];split.
all:try(unfold vector_words;rewrite(Header 0 (or_introl eq_refl)),(Header 16 (or_intror eq_refl));exact(conj D(conj H K))).
all:split;[lia|exact(conj Cap(conj Width(conj Span Apart)))].
Qed.
End Qz112f.

Module Qz1130.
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
Import Qz1104.
Import Qz1126 Qz112f Qz103e.
Theorem resident_list_remove {F}(s t:state 64 F)regions ad off width l(hp:word 64) rv:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
resident_account_list s regions ad off width ->gas_cell s ad off=Word l ->off+8<=40 ->
(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
resident_account_list t regions ad off width.
Proof.
intros C L W Resident Read Off Regions Run.
destruct(resident_slot_at_update s regions ad off width l hp Resident Read Off Regions)as(d & n & cap & Order & Before & Old & Head & Buf & Layout).
set(a:=(ad+n2w off)%w)in *;set(frame:=word_points_to a(Word l))in *.
destruct(removed_builder_layout s t l d hp n cap width frame rv C L W Before Layout Run)as(used & Count & (Words & Size & Cap & Width & Span & _)).
destruct Layout as((D & Nn & K) & Used & _ & _ & _ & Apart).
destruct(Apart a eq_refl)as(_ & Away & Different).
assert(Small:width+32<dimword 64 /\w2n d+n*width<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
pose proof(builder_remove_list_frame s t l d n width rv C L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto)) ltac:(destruct Away;[left;assumption|right;nia]))as Keep.
exists l,d,used,cap;split;[change(memory t a=Word l);rewrite Keep;exact Read|exact(conj Words(conj Size(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))].
Qed.
End Qz1130.

Module Qz1131.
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
Import Qz112d Qz1130.
Theorem catalog_remove_update {F}(s t:state 64 F)hp segments records zones ad k l rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
account_list_catalog t hp segments records zones.
Proof.
intros Cat B A Slot C L W Run;pose proof Cat as [Lists Rows Cover Apart Pairs Limit];constructor;try assumption.
intros peer P j;destruct(decide(ad=peer))as[<-|D],(decide(k=j))as[<-|J].
- apply(resident_list_remove s t (zones ad k) ad (account_list_offset k)(account_list_width k) l hp rv C L W (Lists ad A k) Slot ltac:(destruct k;cbn;lia)(fun b len Own=>Limit ad k b len A Own) Run).
- exact(catalog_remove_sibling s t hp segments records zones ad ad k j l rv Cat B A P (or_intror J) Slot C L W Run).
- exact(catalog_remove_sibling s t hp segments records zones ad peer k k l rv Cat B A P (or_introl D) Slot C L W Run).
- exact(catalog_remove_sibling s t hp segments records zones ad peer k j l rv Cat B A P (or_introl D) Slot C L W Run).
Qed.
End Qz1131.

Module Qz1132.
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
Definition outside_directory_segments (segments:word 64->N->Prop) (hp x:word 64):=
w2n x+8<=w2n hp /\forall b len,segments b len ->Qz1045.outside_bytes x b len.
Theorem constant_directory_frame {F}(s t:state 64 F) heap stop tab size stride lanes segments more (records:word 64->Prop):
builder_index s heap tab size stride segments (fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(more=segments \/more=with_builder_region segments heap stop) ->
(forall x,outside_directory_segments segments heap x ->memory t x=memory s x) ->
builder_index t stop tab size stride more (fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Sep b len a Seg C;apply Same;split.
- pose proof(Qz1103.table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg);unfold contained_word in C;lia.
- intros q n Q;destruct(Sep q n Q)as(T & K & Nn & O);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold contained_word in C;unfold Qz1045.outside_bytes;[destruct T|destruct K|destruct Nn|destruct O];first [left;lia|right;lia]. }
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments (fun _ p=>records p) v ->framed_builder_value t more (fun _ p=>records p) v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
unfold gas_cell;apply(Cell ks ns ord _ _ Layout End Sep tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
exact(Cell ks ns ord pos (2*half) Layout End Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos (2*half) Layout End Sep ns ((2*half+1)*32) _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Qz1132.

Module Qz1133.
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
Import Qz1132.
Theorem catalog_directory_list_layout {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
let frame:=sender_snapshot(outside_directory_segments segments hp)(memory s) in
exists data n cap,w2n l+24<=w2n data /\builder_list_layout s l data hp n cap(account_list_width k)frame.
Proof.
intros [Lists Rows Cover Apart Pairs Limit] A Slot frame.
apply(resident_list_at_use s (zones ad k) ad (account_list_offset k)(account_list_width k)l hp frame (Lists ad A k) Slot).
- intros a [Bound _];exact Bound.
- intros a [_ Outside] b len Z;destruct(Cover ad k b len A Z)as(q & n & Q & L & H).
specialize(Outside q n Q);unfold Qz1045.outside_bytes in *;destruct Outside;[left|right];lia.
Qed.
End Qz1133.

Module Qz1134.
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
Import Qz112d Qz1130.
Import Qz1131 Qz1133 Qz1132 Qz103e.
Theorem directory_remove_update {F}(s t:state 64 F)hp segments records zones tab ad k l rv:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->
mapped s ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
builder_index t hp tab 20 24 segments(fun _ p=>records p) /\account_list_catalog t hp segments records zones.
Proof.
intros Index Cat B A Slot M L W Run;split;[|exact(catalog_remove_update s t hp segments records zones ad k l rv Cat B A Slot (proj1 M) L W Run)].
destruct(catalog_directory_list_layout s hp segments records zones ad k l Cat A Slot)as(d & n & cap & Before & (D & Nn & K) & Used & Cap & Width & Span & Apart).
eapply(constant_directory_frame s t hp hp tab 20 24 3 segments segments records Index (N.le_refl _));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|left;reflexivity|].
intros a Read;destruct(Apart a Read)as(_ & Away & Different).
assert(Small:account_list_width k+32<dimword 64 /\w2n d+n*account_list_width k<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia).
apply(builder_remove_list_frame s t l d n (account_list_width k) rv (proj1 M) L W D Nn Width (proj1 Small)(proj2 Small) Run a (Different 8 ltac:(cbn;auto))).
destruct Away;[left;assumption|right;nia].
Qed.
End Qz1134.

Module Qz1135.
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
Definition added_record (records:word 64->Prop)(ad p:word 64):=p=ad \/records p.
Definition added_zones (zones:list_zones)(ad:word 64)(fresh:account_list_kind->word 64->N->Prop):list_zones:=
fun p k=>if decide(p=ad) then fresh k else zones p k.
Theorem catalog_add_account {F}(s:state 64 F)ad stop segments records zones fresh:
account_list_catalog s ad segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n ad) ->
w2n ad+40<=w2n stop ->
(forall k,resident_account_list s(fresh k)ad(account_list_offset k)(account_list_width k)) ->
(forall k b len,fresh k b len ->w2n ad+40<=w2n b /\w2n b+len<=w2n stop) ->
(forall k j,k<>j ->forall b len q size,fresh k b len ->fresh j q size ->segment_apart b len q size) ->
account_list_catalog s stop(with_builder_region segments ad stop)(added_record records ad)(added_zones zones ad fresh).
Proof.
intros [Lists RecordCover Cover Apart Pairs Limit] Bounds Room New NewBounds NewPairs.
assert(RecLow:forall p,records p ->w2n p+40<=w2n ad).
{ intros p P;destruct(RecordCover p P)as(b & len & R & L & H);specialize(Bounds b len R);lia. }
assert(Inside:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->covers_list_region(with_builder_region segments ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
assert(OldCover:forall b len,covers_list_region segments b len ->covers_list_region(with_builder_region segments ad stop)b len).
{ intros b len(q & size & R & L & H);exists q,size;split;[left;exact R|auto]. }
assert(Old:forall p,added_record records ad p ->p<>ad ->records p)by(intros p [->|R] N;congruence).
constructor.
- intros p In k;unfold added_zones;destruct(decide(p=ad))as[->|N];[apply New|apply Lists;auto].
- intros p [->|R];[apply Inside;lia|apply OldCover,RecordCover;exact R].
- intros p k b len In;unfold added_zones;destruct(decide(p=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);apply Inside;lia.
+ apply OldCover;exact(Cover p k b len (Old p In N) S).
- intros p q k b len P Q;unfold added_zones;destruct(decide(q=ad))as[->|N];intro S.
+ specialize(NewBounds k b len S);destruct P as[->|P];[left;lia|specialize(RecLow p P);left;lia].
+ specialize(Old q Q N)as A;destruct P as[->|P];[specialize(Limit q k b len A S);right;lia|exact(Apart p q k b len P A S)].
- intros p q k j P Q Different b len c size;unfold added_zones;destruct(decide(p=ad))as[->|N],(decide(q=ad))as[->|N'];intros X Y.
+ apply(NewPairs k j ltac:(tauto) b len c size X Y).
+ specialize(NewBounds k b len X);pose proof(Limit q j c size (Old q Q N') Y);right;lia.
+ specialize(NewBounds j c size Y);pose proof(Limit p k b len (Old p P N) X);left;lia.
+ exact(Pairs p q k j (Old p P N)(Old q Q N') Different b len c size X Y).
- intros p k b len P;unfold added_zones;destruct(decide(p=ad))as[->|N];intro S.
+ exact(proj2(NewBounds k b len S)).
+ pose proof(Limit p k b len (Old p P N) S);lia.
Qed.
End Qz1135.

Module Qz1136.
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
Import Qz1124 Qz1135.
Definition catalog_region_transition (hp:word 64)(old new:word 64->N->Prop):=
forall b len,new b len ->old b len \/w2n hp<=w2n b.
Lemma region_transition_trans hp (mid:word 64) old next final:
w2n hp<=w2n mid ->catalog_region_transition hp old next ->catalog_region_transition mid next final ->catalog_region_transition hp old final.
Proof. intros G A B b len F;destruct(B b len F)as[X|L];[exact(A b len X)|right;lia]. Qed.


Lemma region_transition_update (hp stop:word 64) records (zones:list_zones) ad k (updated:word 64->N->Prop):
(updated=zones ad k \/updated=with_builder_region(zones ad k)hp stop) ->
catalog_region_transition hp(catalog_regions records zones)(catalog_regions records(replace_list_zones zones ad k updated)).
Proof.
intros Shape b len(p & j & P & S);unfold replace_list_zones in S;destruct(decide _)as[(-> & ->)|N].
- destruct Shape as[->| ->];[left;exists ad,k;auto|];destruct S as[S|(-> & ->)];[left;exists ad,k;auto|right;lia].
- left;exists p,j;auto.
Qed.
Lemma region_transition_new_record (hp:word 64) records zones (fresh:account_list_kind->word 64->N->Prop):
(forall k b len,fresh k b len ->w2n hp<=w2n b) ->
catalog_region_transition hp(catalog_regions records zones)(catalog_regions(added_record records hp)(added_zones zones hp fresh)).
Proof.
intros Low b len(p & k & A & S);unfold added_zones in S;destruct(decide(p=hp))as[->|N];[right;exact(Low k b len S)|].
left;exists p,k;destruct A as[Eq|A];[contradiction|auto].
Qed.
Definition directory_growth (hp:word 64)(segments:word 64->N->Prop) records zones (more:word 64->N->Prop) rs zs:=
(forall b len,segments b len ->more b len) /\(forall p,rs p ->records p \/w2n hp<=w2n p) /\catalog_region_transition hp(catalog_regions records zones)(catalog_regions rs zs).
Lemma directory_growth_refl hp segments records zones:directory_growth hp segments records zones segments records zones.
Proof. split;[auto|split;[auto|intros b len R;left;exact R]]. Qed.
Lemma directory_growth_trans hp (mid:word 64) seg records zones next rs zs more final fs:
w2n hp<=w2n mid ->directory_growth hp seg records zones next rs zs ->directory_growth mid next rs zs more final fs ->
directory_growth hp seg records zones more final fs.
Proof. intros G [E [R P]] [E' [R' P']];split;[auto|split;[|exact(region_transition_trans hp mid _ _ _ G P P')]].
intros p F;destruct(R' p F)as[X|L];[exact(R p X)|right;lia]. Qed.
End Qz1136.

Module Qz1137.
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
Import Qz1136.
Theorem catalog_row_update {F}kind(s t:state 64 F)hp segments records zones ad k l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot W M H High Arg Id V Run.
pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
pose proof(Lists ad A k)as Live;rewrite <- W in Live.
destruct(written_resident_account_row kind s t (zones ad k) ad (account_list_offset k) l hp idx rv M H High Arg Id V Live Slot ltac:(destruct k;cbn;lia) (fun b len Own=>Limit ad k b len A Own) Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
rewrite W in Post.
destruct(catalog_finish_write s t hp stop segments records zones ad k updated Cat A (proj1 Grow) B Shape Post
(fun peer j Reg Dist=>catalog_row_sibling kind s t hp segments records zones ad peer k j l idx rv Cat B A Reg Dist Slot W M H High Arg Id V Run))
as(more & Same & Final).
exists stop,more,(replace_list_zones zones ad k updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(region_transition_update hp stop records zones ad k updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End Qz1137.

Module Qz1138.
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
Import Qz1137 Qz1133 Qz1132.
Import Qz1136.
Theorem directory_row_update {F}kind(s t:state 64 F)hp segments records zones tab ad k l idx rv:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\builder_index t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot W M H High Arg Id V Run.
destruct(catalog_row_update kind s t hp segments records zones ad k l idx rv Cat B A Slot W M H High Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(catalog_directory_list_layout s hp segments records zones ad k l Cat A Slot)as(data & n & cap & Before & Layout);rewrite <-W in Layout.
pose proof(concrete_builder_row_frame kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(constant_directory_frame s t hp stop tab 20 24 3 segments more records Index (proj1 Grow));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End Qz1138.

Module Qz1139.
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
Import Qz110c Qz1088.
Lemma nonce_appended_layout {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->builder_list_layout s l data hp count cap 16 frame ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
w2n l+24<=w2n base /\forall later:word 64,w2n hp<=w2n later ->builder_list_layout t l base later (count+1) slots 16 frame.
Proof.
intros M H High L BelowD BelowH Layout Id Value Run;cbn zeta.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(pushed_builder_layout entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w 16)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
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
split;[exact Below|intros later HighLater].
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*16)by(unfold ptr;rewrite word_mul_n2w;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
assert(Header:forall off,off<=16 ->gas_cell t l off=gas_cell z l off).
{ intros off Bound;unfold gas_cell;rewrite(f_equal(fun x=>memory x (l+n2w off)%w)End:memory t _=memory v _),CellsN,Cells;[reflexivity| |];
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap_limit);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))];unfold vector_words;rewrite !Header by lia;exact Words.
Qed.
End Qz1139.

Module Qz113a.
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
Import Qz110c Qz1088.
Import Qz1128 Qz1129 Qz17c Qz1127.
Lemma nonce_append_frontier {F}(s t:state 64 F)l data hp count cap frame ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->
builder_list_layout s l data hp count cap 16 frame ->evaluate(nonce_append,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t(pushed_end hp count cap 16) /\w2n hp+(if count<?cap then 0 else 16*cap*2)<=w2n(pushed_end hp count cap 16)<=w2n heap_limit.
Proof.
intros M H High L ((D & Nn & K) & Count & Cap & Width & Span & Apart) Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root nonce_append s) Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\16*cap*2<dimword 64)by(change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier entry z l hp count cap 16 slot M H High (proj1 Fit) Count (proj2 Fit) eq_refl eq_refl Nn K Get)as(Ptr & Room).
split;[|exact Room];change(heap_ptr_at(state_frame t)(pushed_end hp count cap 16));rewrite End;change(heap_ptr_at last(pushed_end hp count cap 16)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (p,en) (proj1(mapped_preserved _ _ _ _ Get M)) eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qz113a.

Module Qz113b.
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
Import Qz1139 Qz1089.
Import Qz1104 Qz1126 Qz113a Qz1129 Qz1127 Qz17c Qz1103.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1105 Qz111f Qz1106.
Theorem catalog_nonce_sibling {F}(s t:state 64 F)hp segments records zones ad peer j l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/NonceList<>j) ->gas_cell s ad 24=Word l ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
resident_account_list t(zones peer j)peer(account_list_offset j)(account_list_width j).
Proof.
intros Cat Bounds A Reg Dist Slot M H High L Id Value Run.
destruct(catalog_sibling_layout s hp segments records zones ad peer NonceList j l Cat Bounds A Reg Dist Slot)as(data & count & cap & BeforeData & Layout).
set(frame:=sender_snapshot(account_list_reads peer j(zones peer j))(memory s))in *.
change(builder_list_layout s l data hp count cap 16 frame)in Layout.
refine(resident_list_reads_frame s t (zones peer j) peer j _ _);[destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer Reg j)|].
intros a Owned;change(cells frame a)in Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold Qz1045.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq Layq Iq Vq Final a Owned).
change(memory(state_frame q)a=memory s a);rewrite Same;reflexivity.
Qed.
End Qz113b.

Module Qz113c.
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
Import Qz1139 Qz1089.
Import Qz1104 Qz1126 Qz113a Qz1129 Qz1127 Qz17c Qz1103.
Theorem written_resident_nonce {F}(s t:state 64 F)regions ad l hp idx val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
resident_account_list s regions ad 24 16 ->gas_cell s ad 24=Word l ->(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\((more=regions /\stop=hp) \/(more=with_builder_region regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\gas_cell t ad 24=Word l /\resident_account_list t more ad 24 16.
Proof.
intros M H High L Id Value Resident Cell Regions Run.
destruct(resident_slot_at_update s regions ad 24 16 l hp Resident Cell ltac:(lia) Regions)as(data & count & cap & Order & BeforeData & Old & Head & Buf & Layout).
set(a:=(ad+n2w 24)%w)in *;set(frame:=word_points_to a(Word l))in *.
assert(BeforeHeap:w2n l+24<=w2n hp)by lia.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
assert(Header:forall off,off<=16 ->gas_cell z l off=gas_cell s l off).
{ intros off Bound;refine(nonce_loop_frame data count val (l+n2w off)%w ltac:(pose proof(w2n_lt heap_limit);lia) _ 0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
left;rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia. }
assert(Field:gas_cell z ad 24=Word l).
{ change(memory z a=Word l);rewrite(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(left;unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia) 0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl)));exact Cell. }
assert(Ptr:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (While remove_guard nonce_step,scan) (proj1 M) eq_refl _ _ R);exact H).
exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
exists l,data,count,cap;split;[exact Field|split;[change(vector_words z l data count cap);unfold vector_words;rewrite !Header by lia;exact(proj1 Layout)|]].
exact(conj Size(conj Cap(conj Width(conj Order(conj BeforeData(conj Span(conj Head Buf))))))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
destruct(nonce_appended_layout q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq BeforeData BeforeHeap Layq Iq Vq Final)as(Below & Post).
pose proof(mapped_preserved _ scan _ _ R M)as Mq.
destruct(nonce_append_frontier q z l data hp count cap frame ret Mq Hq High Lq Layq Final)as(Ptr & Room).
assert(Field:gas_cell z ad 24=Word l).
{ change(memory z a=Word l);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret Mq Hq High Lq Layq Iq Vq Final a eq_refl).
change(memory(state_frame q)a=Word l);rewrite Same;exact Cell. }
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
destruct(Post hp(N.le_refl _))as(Words & NewCount & _);exists l,data,(count+1),cap;split;[exact Field|exact(conj Words(conj NewCount(conj Cap(conj Width(conj Order(conj Below(conj Span(conj Head Buf))))))))].
+ set(stop:=heap_next hp(n2w(16*cap*2)))in *;exists stop,(with_builder_region regions hp stop);split;[exact Ptr|split;[lia|split;[right;split;[reflexivity|lia]|split]]].
* intros b len [S|(-> & ->)];[specialize(Regions b len S)|];lia.
* split;[exact Field|]. destruct(Post stop ltac:(lia))as(Words & NewCount & NewCap & _ & NewSpan & _).
exists l,hp,(count+1),(cap*2);split;[exact Field|split;[exact Words|split;[exact NewCount|split;[exact NewCap|split;[exact Width|split;[exact Order|split;[exact Below|split;[exact NewSpan|split]]]]]]]].
-- destruct Head as(b & len & Rb & Low & End);exists b,len;split;[left;exact Rb|auto].
-- exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End Qz113c.

Module Qz113d.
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
Import Qz1139 Qz1089.
Import Qz1104 Qz1126 Qz113a Qz1129 Qz1127 Qz17c Qz1103.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1105 Qz111f Qz1106.
Import Qz113b Qz1125 Qz1124 Qz113c.
Import Qz1136.
Theorem catalog_nonce_update {F}(s t:state 64 F)hp segments records zones ad l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad 24=Word l ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot M H High L I V Run.
pose proof Cat as [Lists Rows Cover Apart Pairs Limit].
destruct(written_resident_nonce s t (zones ad NonceList) ad l hp idx val ret M H High L I V (Lists ad A NonceList) Slot (fun b len Own=>Limit ad NonceList b len A Own) Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
destruct(catalog_finish_write s t hp stop segments records zones ad NonceList updated Cat A (proj1 Grow) B Shape Post
(fun peer j Reg Dist=>catalog_nonce_sibling s t hp segments records zones ad peer j l idx val ret Cat B A Reg Dist Slot M H High L I V Run))
as(more & Same & Final).
exists stop,more,(replace_list_zones zones ad NonceList updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(region_transition_update hp stop records zones ad NonceList updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End Qz113d.

Module Qz113e.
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
Import Qz1139 Qz1089.
Import Qz1104 Qz1126 Qz113a Qz1129 Qz1127 Qz17c Qz1103.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1105 Qz111f Qz1106.
Theorem nonce_count_frame {F}(s t:state 64 F)hp l idx val ret data count cap frame:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
builder_list_layout s l data hp count cap 16 frame ->evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Id Value Layout Run a Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w count) v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)nonce_append,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:has_word scan(strlit "p")data /\has_word scan(strlit "i")(n2w 0) /\has_word scan(strlit "n")(n2w count) /\has_word scan(strlit "new_nonce")val /\has_word scan(strlit "idx")idx /\has_word scan(strlit "l")l).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(nonce_loop_frame data count val a ltac:(pose proof(w2n_lt heap_limit);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold Qz1045.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia) P J N V R (or_intror(ex_intro _ ret eq_refl))).
- pose proof(nonce_miss_frame 0 scan q J R)as Same.
assert(Lq:has_word q(strlit "l")l /\has_word q(strlit "idx")idx /\has_word q(strlit "new_nonce")val).
{ repeat split;unfold has_word;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(framed_sound key (While remove_guard nonce_step) eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:heap_ptr_at q hp)by(change(heap_ptr_at(state_frame q)hp);rewrite Same;exact H).
assert(Layq:builder_list_layout q l data hp count cap 16 frame)by(change(builder_list_layout(state_frame q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(nonce_append_frame q z l data hp count cap frame idx val ret (mapped_preserved _ scan _ _ R M) Hq High Lq Layq Iq Vq Final a Owned).
change(memory(state_frame q)a=memory s a);rewrite Same;reflexivity.
Qed.
End Qz113e.

Module Qz113f.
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
Import Qz1139 Qz1089.
Import Qz1104 Qz1126 Qz113a Qz1129 Qz1127 Qz17c Qz1103.
Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1105 Qz111f Qz1106.
Import Qz113b Qz1125 Qz1124 Qz113c.
Import Qz113d Qz1133 Qz113e Qz1132 Qz1102.
Import Qz1136.
Theorem directory_nonce_update {F}(s t:state 64 F)hp segments records zones tab ad l idx val ret:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->gas_cell s ad 24=Word l ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) /\directory_growth hp segments records zones more records zones' /\builder_index t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot M H High L I V Run.
destruct(catalog_nonce_update s t hp segments records zones ad l idx val ret Cat B A Slot M H High L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(catalog_directory_list_layout s hp segments records zones ad NonceList l Cat A Slot)as(data & n & cap & Before & Layout).
pose proof(nonce_count_frame s t hp l idx val ret data n cap _ M H High L I V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(constant_directory_frame s t hp stop tab 20 24 3 segments more records Index (proj1 Grow));[rewrite(proj2 M);exact(proj2(mapped_preserved _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End Qz113f.

Module Qz1140.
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
Lemma repack_catalog_directory {F}(s t:state 64 F)hp (stop:word 64) tab segments more records oldzones newzones:
catalog_directory s hp tab segments records oldzones ->heap_ptr_at t stop ->88<=w2n hp ->w2n hp<=w2n stop ->
(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
builder_index t stop tab 20 24 more(fun _ p=>records p) ->account_list_catalog t stop more records newzones ->
catalog_directory t stop tab more records newzones.
Proof.
intros(_ & Name & Floor & Bounds & _ & _) H Lower G Shape Tab Index Cat;split;[exact H|split;[rewrite Tab;exact Name|split;[exact Floor|split;[|auto]]]].
intros b len Seg;destruct Shape as[->|(-> & Room)];[specialize(Bounds b len Seg);lia|].
destruct Seg as[S|(-> & ->)];[specialize(Bounds b len S);lia|].
lia.
Qed.
End Qz1140.

Module Qz1141.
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
Theorem fill_catalog_account {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_fields s ->
heap_ptr_at s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n heap_limit ->aligned 3 tab1 ->has_word s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached ensure_fields s ensure_publish caller ->has_word caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->
evaluate(ensure_fields,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\builder_segments_agree s t segments.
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
- split;[intros k b len R;specialize(Range k b len R);lia|]. intros b len a OldSeg Cell;rewrite(Final b len a (or_introl OldSeg) Cell);apply Before;specialize(Bounds b len OldSeg);unfold contained_word in Cell;lia.
Qed.
End Qz1141.

Module Qz1142.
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
Theorem allocate_catalog_account {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start ensure_allocate s ->
heap_ptr_at s ad ->sourceBase<=w2n ad<=w2n heap_limit ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->has_word s(strlit "addr")key ->
builder_index s ad accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(ensure_allocate,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,heap_ptr_at t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n heap_limit /\
builder_index t hp accounts 20 24 (with_builder_region segments ad end_fields) (fun _ p=>added_record records ad p) /\account_list_catalog t hp (with_builder_region segments ad end_fields)(added_record records ad)(added_zones zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\builder_segments_agree s t segments.
Proof.
intros M B Enter H (Low & High) Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(account_header_allocation s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply catalog_frame;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(fill_catalog_account start entry fin ad tab1 accounts rv segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments (fun _ p=>records p) Mem Dom Endian In) EntryCatalog Bounds
ltac:(intros caller k Here K;unfold has_word in K,Ke;rewrite(account_publish_addr F entry caller (proj1 Me) Here),Ke in K;injection K as <-;exact(conj Fit Query)) Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(heap_ptr_at(state_frame t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(builder_index(state_frame t)hp accounts 20 24 (with_builder_region segments ad end_fields)(fun _ p=>added_record records ad p));rewrite Exit;exact Next|split].
- eapply catalog_frame;[exact Lists|lia| |auto|].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(state_frame t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. intros b len a OldSeg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qz1142.

Module Qz1143.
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
Lemma catalog_same_frame {F}(s t:state 64 F)(hp:word 64)(segments:word 64->N->Prop) records zones:
state_frame t=state_frame s ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->account_list_catalog s hp segments records zones ->account_list_catalog t hp segments records zones.
Proof. intros E Bounds Old;eapply catalog_frame;[exact Old|lia|exact Bounds|auto|intros b len x S C;change(memory(state_frame t)x=memory s x);rewrite E;reflexivity]. Qed.
Theorem ensure_catalog_account {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->has_word s(strlit "addr")key ->
builder_index s hp accounts 20 24 segments (fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',heap_ptr_at t next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
builder_index t next accounts 20 24 more (fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\directory_growth hp segments records zones more records' zones' /\builder_segments_agree s t segments.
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
+ split;[exact Member|split;[apply directory_growth_refl|]];intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:heap_ptr_at entry hp)by(change(heap_ptr_at(state_frame entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(state_frame entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:builder_index entry hp accounts 20 24 segments (fun _ p=>records p))by(change(builder_index(state_frame entry)hp accounts 20 24 segments (fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(allocate_catalog_account start entry fin hp accounts key (ValWord ptr) segments records zones M B (reached_trans _ _ _ _ _ _ Enter At) He (conj Low High) Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & Kept).
injection Result as Eq;subst ptr.
exists next,(with_builder_region segments hp end_fields),(added_record records hp),(added_zones zones hp fresh);split;[change(heap_ptr_at(state_frame t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len [Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(builder_index(state_frame t)next accounts 20 24 (with_builder_region segments hp end_fields)(fun _ p=>added_record records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p [->|R];[right;lia|left;exact R]|apply region_transition_new_record;exact NewRange]]|]];intros b len a Seg Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(state_frame entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End Qz1143.

Module Qz1144.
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
Import Qz1136.
Lemma catalog_directory_floor {F}(s:state 64 F)hp tab segments records zones:
mapped s ->catalog_directory s hp tab segments records zones ->88<=w2n hp.
Proof.
intros M(_ & _ & _ & _ & Index & _);destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp M Layout)as Low;unfold sourceBase in Low;lia.
Qed.
Theorem catalog_directory_row {F}kind(s t:state 64 F)hp tab segments records zones ad k l idx rv:
catalog_directory s hp tab segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->row_width kind=account_list_width k ->
mapped s ->w2n hp<=w2n heap_limit ->eval s(row_list kind)=Some(ValWord l) ->has_word s(strlit "idx")idx ->row_values kind s ->
evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more records zones' /\catalog_directory t stop tab more records zones'.
Proof.
intros Dir A Slot W M Hi Arg Id V Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Cat).
destruct(directory_row_update kind s t hp segments records zones tab ad k l idx rv Index Cat (fun b len Own=>proj2(proj2(Bounds b len Own))) A Slot W M H Hi Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Next & Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(repack_catalog_directory s t hp stop tab segments more records zones new Dir Ptr (catalog_directory_floor s hp tab segments records zones M Dir)(proj1 Grow) Shape _ Next Lists).
exact(run_keeps_key _ _ (proj1 accounts_key_preserved) (row_update kind,s) (proj1 M) ltac:(destruct kind;vm_compute;reflexivity) _ _ Run).
Qed.
Theorem catalog_directory_nonce {F}(s t:state 64 F)hp tab segments records zones ad l idx val rv:
catalog_directory s hp tab segments records zones ->records ad ->gas_cell s ad 24=Word l ->mapped s ->w2n hp<=w2n heap_limit ->
has_word s(strlit "l")l ->has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->
evaluate(nonce_count_entry,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more records zones' /\catalog_directory t stop tab more records zones'.
Proof.
intros Dir A Slot M Hi L I V Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Cat).
destruct(directory_nonce_update s t hp segments records zones tab ad l idx val rv Index Cat (fun b len Own=>proj2(proj2(Bounds b len Own))) A Slot M H Hi L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Next & Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(repack_catalog_directory s t hp stop tab segments more records zones new Dir Ptr (catalog_directory_floor s hp tab segments records zones M Dir)(proj1 Grow) Shape _ Next Lists).
exact(run_keeps_key _ _ (proj1 accounts_key_preserved) (nonce_count_entry,s) (proj1 M) eq_refl _ _ Run).
Qed.
Import Qz1143 Qz1127.
Lemma catalog_directory_same_frame {F}(s t:state 64 F)hp tab segments records zones:
state_frame t=state_frame s ->catalog_directory s hp tab segments records zones ->catalog_directory t hp tab segments records zones.
Proof.
intros E (H & Name & Floor & B & Index & Lists);split;[change(heap_ptr_at(state_frame t)hp);rewrite E;exact H|split].
- change(FLOOKUP(globals(state_frame t))(strlit "bal_accounts")=Some(ValWord tab));rewrite E;exact Name.
- split;[exact Floor|split;[exact B|split]].
+ change(builder_index(state_frame t)hp tab 20 24 segments(fun _ p=>records p));rewrite E;exact Index.
+ exact(catalog_same_frame s t hp segments records zones E (fun b len Own=>proj2(proj2(B b len Own))) Lists).
Qed.
Theorem catalog_directory_remove {F}(s t:state 64 F)hp tab segments records zones ad k l rv:
catalog_directory s hp tab segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
mapped s ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w(account_list_width k)) ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
catalog_directory t hp tab segments records zones.
Proof.
intros Dir A Slot M L W Run;pose proof Dir as(H & Name & Floor & B & Index & Cat).
destruct(directory_remove_update s t hp segments records zones tab ad k l rv Index Cat (fun b len Own=>proj2(proj2(B b len Own))) A Slot M L W Run)as(Next & Lists).
split;[|split;[|exact(conj Floor(conj B(conj Next Lists)))]].
- unfold heap_ptr_at;rewrite(run_keeps_key _ _ growth_copy_heap_closed (function_body guestFn_bal_list_remove_idx,s)(proj1 M) eq_refl _ _ Run);exact H.
- rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_list_remove_idx,s)(proj1 M) eq_refl _ _ Run);exact Name.
Qed.
End Qz1144.

Module Qz1145.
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

Import Qz1144 Qz1136 Qz1132.
Theorem catalog_external_write {F}(s t:state 64 F)hp stop tab segments more records zones (writes:word 64->N->Prop):
catalog_directory s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
heap_ptr_at t stop ->w2n hp<=w2n stop ->(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall x,w2n x+8<=w2n hp ->(forall b n,writes b n ->Qz1045.outside_bytes x b n) ->memory t x=memory s x) ->
(forall b n,writes b n ->covers_list_region segments b n) ->
(forall ad b n,records ad ->writes b n ->segment_apart ad 40 b n) ->
(forall ad k p len b n,records ad ->zones ad k p len ->writes b n ->segment_apart p len b n) ->
catalog_directory t stop tab more records zones /\directory_growth hp segments records zones more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same Covered RecordsAway ListsAway.
pose proof Dir as(OldH & Name & Floor & Bounds & I & Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Ext:forall b n,segments b n ->more b n)by(intros b n S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]).
split;[|split;[exact Ext|split;[auto|intros b n R;left;exact R]]].
refine(repack_catalog_directory s t hp stop tab segments more records zones zones Dir H (catalog_directory_floor s hp tab segments records zones M Dir) G Shape Tab _ _).
- refine(constant_directory_frame s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl (or_introl(or_introl eq_refl)) _ _).
+ destruct Shape as[S|(S & _)];auto.
+ intros x [Bound Out];apply Same;[exact Bound|].
intros b n W;destruct(Covered b n W)as(p & len & R & L & U);destruct(Out p len R);unfold Qz1045.outside_bytes;[left|right];lia.
- assert(Inc:forall p n,covers_list_region segments p n ->covers_list_region more p n)by(intros p n(q & len & Q & L & U);exists q,len;auto).
constructor;try assumption.
+ intros ad A k;refine(resident_list_reads_frame s t _ ad k (Lists ad A k) _).
intros x X;apply Same.
* destruct(catalog_read_segment s hp segments records zones ad k x Cat (fun b len Own=>proj2(proj2(Bounds b len Own))) A X)as(b & n & W & C);specialize(Bounds b n W);unfold contained_word in C;lia.
* intros b n W;destruct X as[->|(p & len & R & C)].
-- destruct(Rows ad A)as(q & cap & Q & L & U);specialize(Bounds q cap Q);destruct(RecordsAway ad b n A W);unfold Qz1045.outside_bytes;assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[left|right];lia.
-- destruct(ListsAway ad k p len b n A R W);unfold contained_word in C;unfold Qz1045.outside_bytes;[left|right];lia.
+ intros;apply Inc,Rows;assumption.
+ intros;apply Inc;eapply Cover;eassumption.
+ intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End Qz1145.

Module Qz1146.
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
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63 Qzd64.
Import Qzd5a Qzcb7.
Import Qze78 Qz10e3 Qz10e4 Qz10e8 Qz10e1 Qz10e0 Qze50 Qz107e.
Import Qz10e9 Qz110b Qz1103 Qz1104 Qz1102 Qz111d Qz670.
Import Qz111e Qz1120 Qz111f.
Theorem fresh_catalog_directory {F}(start s t:state 64 F)lower tx tab segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->catalog_directory s tx tab segments records zones ->
exists stop,aligned 3 stop /\w2n tx+72<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\
catalog_directory t stop tab(with_builder_region segments tx stop)records zones.
Proof.
intros M B Enter Prior Saved Cut Run (H & Name & Base & Bounds & I & Resident).
destruct(fresh_call_block_frame start s t lower M B Enter Prior Saved Cut Run)as(old & Ptr & T & Bg & Dom & Byte & Cells).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B Enter Run)as(base & stop & Low & Next & T' & Q & A & Size & Layout).
rewrite T in T';injection T' as <-.
exists stop;split;[exact A|split;[exact Size|split;[exact T|split;[exact Q|split]]]].
- rewrite(run_keeps_key _ _ (proj1 fresh_keeps_directory) (_,s)(path_code _ _ (proj1 M) _ _ Enter)(proj2 fresh_keeps_directory) _ _ Run);exact Name.
- split;[exact Base|split].
+ intros b len [S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ split.
* apply(extend_builder_index_above s t tx stop tab 20 24 3 segments (fun _ p=>records p) 88 I ltac:(lia) Dom Byte eq_refl (or_introl(or_introl eq_refl)) Base);[intros b len S;specialize(Bounds b len S);lia|exact Cells].
* eapply catalog_frame;[exact Resident|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|intros;left;assumption|].
intros b len a S Cell;apply Cells;specialize(Bounds b len S);unfold contained_word in Cell;lia.
Qed.
End Qz1146.

Module Qz1147.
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

Import Qz1144 Qz1136 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55 Qz1142.
Lemma catalog_directory_same_data {F}(s t:state 64 F)hp tab segments records zones:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_directory s hp tab segments records zones ->
catalog_directory t hp tab segments records zones.
Proof.
intros D Dom Byte (H & Name & Floor & Bounds & I & Cat).
pose proof(f_equal fst D:memory t=memory s)as Mem;pose proof(f_equal snd D:globals t=globals s)as Gl.
split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[rewrite Gl;exact Name|split;[exact Floor|split;[exact Bounds|split]]]].
- exact(builder_index_transport s t hp tab 20 24 segments(fun _ p=>records p) Mem Dom Byte I).
- eapply catalog_frame;[exact Cat|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|auto|intros b len a S C;rewrite Mem;reflexivity].
Qed.
Definition outside_catalog (records:word 64->Prop)(zones:list_zones) (buf:word 64) n:=
(forall ad,records ad ->segment_apart ad 40 buf n) /\forall ad k p len,records ad ->zones ad k p len ->segment_apart p len buf n.
Lemma catalog_directory_storage_key_frame {F}(s t:state 64 F)hp tab segments records zones buf:
mapped s ->catalog_directory s hp tab segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
catalog_directory t hp tab segments records zones.
Proof.
intros M Dir Gl Dom Byte Keep Cover (Rows & Away).
refine(proj1(catalog_external_write s t hp hp tab segments segments records zones (fun b len=>b=buf /\len=52) Dir M Dom Byte
ltac:(unfold heap_ptr_at;rewrite Gl;exact(proj1 Dir)) (N.le_refl _) (or_introl eq_refl) ltac:(rewrite Gl;reflexivity) _ _ _ _)).
- intros x B Out;apply Keep;exact(Out buf 52(conj eq_refl eq_refl)).
- intros b len(-> & ->);exact Cover.
- intros ad b len R (-> & ->);exact(Rows ad R).
- intros ad k p len b n A Z(-> & ->);exact(Away ad k p len A Z).
Qed.
End Qz1147.

Module Qz1148.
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
Import Qz1147 Qz1144 Qz111f Qz1136 Qz10ff Qz1104 Qzbfc.
Theorem get_code_storage_key_transition {F}(s t:state 64 F)buf rv:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
(memory_globals t=memory_globals s /\memaddrs t=memaddrs s /\be t=be s) \/
exists u mid,
reached getcode s (mark_read_call 40 "k")u /\has_word u(strlit "k")buf /\
globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\unchanged_around_bytes s u(w2n buf)52 /\
evaluate(mark_read_call 40 "k",u)=(None,mid) /\
memory_globals t=memory_globals mid /\memaddrs t=memaddrs mid /\be t=be mid.
Proof.
intros M Sk Fit Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t rv (proj1 M) Run)as[Data|(en & last & At & Body & Before & Final)].
- left;exact(conj Data(conj Dom Byte)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by(exact(Qz10ff.reached_byte_order _ _ _ _ At)).
rewrite(proj1 code_insert_suffix)in Body,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Body)as(vs & b & ls & rt & val & z & last' & A & L & AtMake & Make & Here & Tail & Close & Tick).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>set(mk:=entry)in * end.
assert(Sk':FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Sk).
pose proof(storage_key_result mk z buf (ValWord key)(proj1 Me) Sk' Fit Make)as Id;injection Id as ->.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Key:has_word u(strlit "k")buf)by(apply bind_same).
pose proof(reached_child _ _ _ _ _ _ Here (seq_left_run _ _ _))as Visit.
destruct(storage_key_range mk z buf _ (proj1 Me) Sk' Fit Make)as(Gz & Around).
assert(Gl:globals u=globals s)by(change(globals z=globals s);rewrite Gz;exact Ge).
assert(Du:memaddrs u=memaddrs s)by(change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Make));exact De).
assert(Bu:be u=be s)by(change(be z=be s);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact Be).
assert(Read:unchanged_around_bytes s u(w2n buf)52)by(intros a O;change(memory z a=memory s a);rewrite(Around a O);change(memory en a=memory s a);rewrite(f_equal fst Before:memory en=memory s);reflexivity).
pose proof(mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Make Me))as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid).
{ rewrite Final;change(memory_globals(state_frame last)=memory_globals mid);rewrite Close;exact LastData. }
assert(SameDom:memaddrs t=memaddrs mid)by(now rewrite(proj2 Mt),(proj2 Mm)).
assert(SameByte:be t=be mid).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be). }
right;exists u,mid.
exact(conj Visit(conj Key(conj Gl(conj Du(conj Bu(conj Read(conj Write(conj All(conj SameDom SameByte))))))))).
Qed.

Theorem catalog_get_code {F}(s t:state 64 F)hp tab segments records zones buf rv
(preserved:state 64 F->word64->(word64->N->Prop)->Prop):
mapped s ->catalog_directory s hp tab segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
preserved s hp segments ->
(forall x y h rs,w2n hp<=w2n h ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->preserved x h rs ->preserved y h rs) ->
(forall u mid,reached getcode s (mark_read_call 40 "k")u ->has_word u(strlit "k")buf ->catalog_directory u hp tab segments records zones ->globals u=globals s ->memaddrs u=memaddrs s ->be u=be s ->unchanged_around_bytes s u(w2n buf)52 ->
evaluate(mark_read_call 40 "k",u)=(None,mid) ->exists stop more,w2n hp<=w2n stop /\directory_growth hp segments records zones more records zones /\catalog_directory mid stop tab more records zones /\preserved mid stop more) ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists stop more,w2n hp<=w2n stop /\directory_growth hp segments records zones more records zones /\catalog_directory t stop tab more records zones /\preserved t stop more.
Proof.
intros M Dir Sk Fit Cover Away InitialPreserved Preserve Mark Run.
destruct(get_code_storage_key_transition s t buf rv M Sk Fit Run)
as[(Data & Dom & Byte)|(u & mid & At & Key & Gl & Dom & Byte & Read & Write & Final & SameDom & SameByte)].
- exists hp,segments;split;[lia|split;[apply directory_growth_refl|split]].
+ exact(catalog_directory_same_data s t hp tab segments records zones Data Dom Byte Dir).
+ exact(Preserve s t hp segments (N.le_refl _) Data Dom Byte InitialPreserved).
- pose proof(catalog_directory_storage_key_frame s u hp tab segments records zones buf M Dir Gl Dom Byte Read Cover Away)as D.
destruct(Mark u mid At Key D Gl Dom Byte Read Write)as(stop & more & Grow & Progress & After & Marked).
exists stop,more;split;[exact Grow|split;[exact Progress|split]].
+ exact(catalog_directory_same_data mid t stop tab more records zones Final SameDom SameByte After).
+ exact(Preserve mid t stop more Grow Final SameDom SameByte Marked).
Qed.
End Qz1148.

Module Qz1149.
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
Definition directory_table_piece {F}(s:state 64 F)(heap tab:word 64) size stride segments b len:=
exists ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap /\w2n ord+(cap+1)*8<=w2n heap /\2<=cap /\
gas_cell s tab 80=Word(n2w cap) /\
separated_segments segments tab stride ks ns ord cap /\table_segment tab ks ns ord cap stride b len.
Theorem directory_table_piece_frame {F}(s t:state 64 F) heap stop tab size stride lanes segments more (records:word 64->Prop):
builder_index s heap tab size stride segments (fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->table_key_width size ->
(more=segments \/more=with_builder_region segments heap stop) ->
(forall b len,directory_table_piece s heap tab size stride segments b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
builder_index t stop tab size stride more (fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->2<=cap ->
gas_cell s tab 80=Word(n2w cap) ->separated_segments segments tab stride ks ns ord cap ->forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len a Seg C;apply(Same b len);[exists ks,ns,ord,pos,cap;auto 8|exact C]. }
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
separated_segments segments tab stride ks ns ord cap ->separated_segments more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len [Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold table_outside_segment;repeat split;right;lia. }
assert(Move:forall v,framed_builder_value s segments (fun _ p=>records p) v ->framed_builder_value t more (fun _ p=>records p) v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(empty_header_transport s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
pose proof(proj2(Head 80 (n2w(2*half)) ltac:(auto)))as Cap.
unfold gas_cell;apply(Cell ks ns ord _ _ Layout End ltac:(lia) Cap Sep tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof(proj2(H 80(n2w(2*half))ltac:(auto)))as Cap.
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:ready_routed_table t tab ks ns ord size stride (2*half) pos next).
{ apply(frame_routed_table s t tab ks ns ord size stride lanes (2*half) pos next Ready ltac:(lia) Ak Step Width Dom Endian).
exact(Cell ks ns ord pos (2*half) Layout End ltac:(lia) Cap Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(owned_table_records s tab ns next _ _ Nodes (H 64 next (or_intror(or_introl eq_refl))) Rows) as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(node_field_word ns i(n2w k))=memory s(node_field_word ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos (2*half) Layout End ltac:(lia) Cap Sep ns ((2*half+1)*32) _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word;rewrite(bounded_node_field ns i (n2w k) (2*half) ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),O;lia. }
apply(Records i v I);unfold node_link in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Qz1149.

Module Qz114a.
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
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.

Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Definition directory_read_piece {F}(s:state 64 F)hp tab segments records (zones:list_zones) (b:word 64) len:=
directory_table_piece s hp tab 20 24 segments b len \/(records b /\len=40) \/
exists ad k,records ad /\gas_cell s ad(account_list_offset k)=Word b /\len=24.
Lemma catalog_header_cover {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->gas_cell s ad(account_list_offset k)=Word l ->
covers_list_region(zones ad k)l 24.
Proof.
intros [Lists Rows Cov Apart Pairs Limit] A Read;destruct(Lists ad A k)as(l' & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & Head & Buf).
rewrite Slot in Read;injection Read as <-;exact Head.
Qed.
Lemma directory_piece_bounds {F}(s:state 64 F)hp tab segments records zones:
catalog_directory s hp tab segments records zones ->forall b len,directory_read_piece s hp tab segments records zones b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros(H & Name & Floor & Bounds & I & Cat)b len [Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(Qz1103.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End b len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _);destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Cat as[_ Rows _ _ _ _];destruct(Rows b R)as(q & n & Q & L & U);specialize(Bounds q n Q);lia.
- destruct(catalog_header_cover s hp segments records zones ad k b Cat A Slot)as(p & n & Z & L & U).
destruct Cat as[_ _ Cov _ _ _];destruct(Cov ad k p n A Z)as(q & m & Q & L' & U');specialize(Bounds q m Q);lia.
Qed.
Lemma catalog_pieces_apart {F}(s:state 64 F)hp tab segments records zones b len:
account_list_catalog s hp segments records zones ->covers_list_region segments b len ->
(forall ad,records ad ->segment_apart ad 40 b len) ->
(forall ad k p n,records ad ->zones ad k p n ->segment_apart p n b len) ->
forall p n,directory_read_piece s hp tab segments records zones p n ->segment_apart p n b len.
Proof.
intros Cat(q & size & Q & L & U) Rows Zones p n [Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece);destruct(Sep q size Q)as(T & K & Nn & O).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[destruct T|destruct K|destruct Nn|destruct O];unfold segment_apart;first[right;lia|left;lia].
- exact(Rows p R).
- destruct(catalog_header_cover s hp segments records zones ad k p Cat A Slot)as(d & size' & Z & L' & U');destruct(Zones ad k d size' A Z);[left|right];lia.
Qed.
End Qz114a.

Module Qz114b.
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
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051 Qz17c.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.

Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a Qz55.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz114a.
Theorem catalog_directory_piece_frame {F}(s t:state 64 F)hp (stop:word 64)tab segments more records zones:
catalog_directory s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
heap_ptr_at t stop ->w2n hp<=w2n stop ->(more=segments \/(more=with_builder_region segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,directory_read_piece s hp tab segments records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
catalog_directory t stop tab more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same;pose proof Dir as(OldH & Name & Floor & Bounds & I & Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Inc:forall p n,covers_list_region segments p n ->covers_list_region more p n).
{ intros p n(q & len & Q & L & U);exists q,len;destruct Shape as[->|(-> & _)];[auto|split;[left;exact Q|auto]]. }
refine(repack_catalog_directory s t hp stop tab segments more records zones zones Dir H (catalog_directory_floor s hp tab segments records zones M Dir) G Shape Tab _ _).
- refine(directory_table_piece_frame s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl (or_introl(or_introl eq_refl)) _ _).
+ destruct Shape as[S|(S & _)];auto.
+ intros b len Seg a C;exact(Same b len (or_introl Seg)a C).
- constructor;try assumption.
+ intros ad A k;destruct(Lists ad A k)as(l & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf).
assert(Field:gas_cell t ad(account_list_offset k)=Word l).
{ unfold gas_cell;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold contained_word].
assert(O:account_list_offset k<=32)by(destruct k;cbn;lia);rewrite frame_slot_offset by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->gas_cell t l off=gas_cell s l off).
{ intros off O;unfold gas_cell;apply(Same l 24);[right;right;exists ad,k;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold vector_words;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
+ intros;apply Inc,Rows;assumption.
+ intros;apply Inc;eapply Cover;eassumption.
+ intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End Qz114b.

Module Qz114c.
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
Import Qzed2 Qzd5b.
Definition account_write_member {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:=
gas_cell s tx 16=Word(table_address r) /\
exists hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) /\
List.In r fresh.

Definition retains_account_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:=
forall r,account_write_member s bs pl rows n bo arr tx log builder r ->
account_write_member t bs pl rows n bo arr tx log builder r.

Lemma account_write_member_in_group {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:
account_write_member s bs pl rows n bo arr tx log builder r ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r fresh.
Proof.
intros(_ & h & os & fs & B & Y & Group & In) Bl Tx Gr.
destruct(record_groups_agree s h hp bs tx _ _ os fs old fresh _ _ B Y Group Bl Tx Gr)as(<- & <-).
exact In.
Qed.

Lemma account_write_member_at_slot {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r(old++fresh) ->gas_cell s tx 16=Word(table_address r) ->
account_write_member s bs pl rows n bo arr tx log builder r.
Proof.
intros B T G InR Slot.
assert(Row:List.In (Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh _ T Row)as(pre & q & post & Cut & ((_ & SlotQ) & _)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:table_address r=table_address q).
{ change(gas_cell s tx 16=Word(table_address q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj1(proj1 G q (in_or_app _ _ _ (or_intror InQ))))as Q.
pose proof(reusable_address_unique s hp hp r q (fresh_instance_is_reusable s hp r R)
(fresh_instance_is_reusable s hp q Q) E)as ->.
split;[exact Slot|exists hp,old,fresh;exact(conj B(conj T(conj G InQ)))].
Qed.

Lemma account_write_header_frame {F}(s t:state 64 F)tx:
w2n tx+72<=dimword 64 ->table_bindings_frame s t tx 72 ->
gas_cell t tx 16=gas_cell s tx 16.
Proof.
intros Fit (_ & Keep);unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma account_write_frame_lists {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t tx)tx_rows fresh ->
instance_group t top(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
gas_cell t tx 16=gas_cell s tx 16 ->
retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros B T G B' T' G' Word r Member.
pose proof(account_write_member_in_group s hp bs pl rows n bo arr tx log builder old fresh r Member B T G)as InR.
split;[rewrite Word;exact(proj1 Member)|exists top,old,fresh;exact(conj B'(conj T'(conj G' InR)))].
Qed.

Lemma table_groups_data_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
w2n hp<=w2n top ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->table_bindings_frame s t bs 80 ->table_bindings_frame s t tx 72 ->
(forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row t tx)tx_rows fresh /\instance_group t top owns(old++fresh).
Proof.
intros owns Block Tx Group Larger BF TF Dom Byte Bs TxF Keep;split.
- apply(transfer_table_bindings s t bs _ _ 80 BF);[|exact Bs|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 TF);[|exact TxF|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ exact(group_data_frame s t hp top owns _ Group Larger Dom Byte Keep).
Qed.

Lemma account_write_member_width {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:
account_write_member s bs pl rows n bo arr tx log builder r ->table_bytes r=20.
Proof.
intros(Slot & hp & old & fresh & B & T & G & InR).
assert(Row:List.In (Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh _ T Row)as(pre & q & post & Cut & ((_ & SlotQ) & Width & _)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:table_address r=table_address q).
{ change(gas_cell s tx 16=Word(table_address q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r (in_or_app _ _ _ (or_intror InR))))as R.
pose proof(proj1(proj1 G q (in_or_app _ _ _ (or_intror InQ))))as Q.
now rewrite(reusable_address_unique s hp hp r q (fresh_instance_is_reusable s hp r R)
(fresh_instance_is_reusable s hp q Q) E).
Qed.

Lemma account_write_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
state_frame t=state_frame s ->retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros Frame r R;change(account_write_member(state_frame t)bs pl rows n bo arr tx log builder r).
now rewrite Frame.
Qed.
End Qz114c.

Module Qz114d.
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
Import Qz10ef Qz114b Qz114a Qz1144 Qz111f Qz1136 Qz1147 Qz1105 Qz1101 Qz1051 Qz17c Qz1103 Qz1104.
Import Qz114c.
Definition catalog_separates_table segments records zones r:=
forall b len,instance_segments r b len ->covers_list_region segments b len /\outside_catalog records zones b len.
Definition external_regions (segments:word 64->N->Prop)(hp stop:word 64):=
if decide(w2n hp+24<=w2n stop) then with_builder_region segments hp stop else segments.
Theorem catalog_owned_record_set_provenance {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_directory s hp directory segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top,let more:=external_regions segments hp top in w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top directory more records zones /\
exists os fs,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os /\List.Forall2(represents_block_row t tx)tx_rows fs /\instance_group t top owns(os++fs) /\
(forall xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s hp owns(xs++ys) ->
(forall q,List.In q(os++fs) ->exists r,List.In r(xs++ys) /\table_address q=table_address r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->table_address r<>tab ->List.In r(os++fs))) /\
gas_cell t tx 16=gas_cell s tx 16 /\
(forall r,List.In r(os++fs) ->apart_from external r) /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->
contained_word b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(H & Name & Floor & Bounds & I & Cat).
set(extra:=fun b len=>directory_read_piece s hp directory segments records zones b len \/external b len).
assert(Size:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Piece|Ext];unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
- exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece).
- exact(BoundsExternal b len Ext). }
assert(Apart:forall h old fresh,heap_ptr_at s h -> List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->apart_from extra item).
{ intros h old fresh P B Y Group item In b len c k [Piece|Ext] Seg.
2:{ exact(ApartExternal h old fresh P B Y Group item In b len c k Ext Seg). }
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(Sep old fresh B Y Group item In c k Seg)as(Cov & Ra & Za).
exact(catalog_pieces_apart s hp directory segments records zones c k Cat Cov Ra Za b len Piece). }
assert(ExtendedQuery:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(Qz10ef.framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit ExtendedQuery Size Apart Run)
as(top & os & fs & P & Align & Hi & Bl & Tx & Group & Grow & Keep & Origin).
pose proof(Grow hp H)as Grows.
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top))by(unfold more,external_regions;destruct(decide _);auto).
exists top;fold more;split;[exact Grows|split].
- split;[intros b len S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]|split;[auto|intros b len R;left;exact R]].
- split.
2:{ exists os,fs;split;[exact Bl|split;[exact Tx|split]].
- split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy & Away);split;[exact Rdy|intros b len c k O Seg;exact(Away b len c k(or_introl O)Seg)].
- split;[intros xs ys B Y Gr;exact(Origin hp xs ys H B Y Gr)|].
pose proof G as(h & _ & _ & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
+ apply(account_write_header_frame s t tx ltac:(pose proof(w2n_lt hp);lia)).
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a Cell;apply(Keep tx 72 a);[left;right;auto|exact Cell].
+ split.
* intros q In b len c k Ext Seg;exact(proj2(proj1 Group q In)b len c k(or_intror(or_intror Ext))Seg).
* split.
-- intros b len a Ext W;exact(Keep b len a (or_intror(or_intror Ext)) W).
-- intros b len a D W;exact(Keep b len a (or_intror(or_introl D)) W). }
refine(catalog_directory_piece_frame s t hp top directory segments more records zones Dir M (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) P Grows Shape _ _).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run).
+ intros b len Seg a C;exact(Keep b len a (or_intror(or_introl Seg)) C).
Qed.
End Qz114d.

Module Qz114e.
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
Import Qzc01 Qz9d.
Import Qzdef Qz114d Qz10e4.
Import Qz114c.
Definition catalog_table_snapshot {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:=
exists old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) /\
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item.
Theorem catalog_snapshot_frame_with_write {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:
let buf:=block_key_address bs in
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
catalog_table_snapshot t hp bs pl rows n bo arr tx log builder segments records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros buf (old & fresh & Block & Tx & Gr & Sep) Lo End High Dom Byte W.
assert(Bs:table_bindings_frame s t bs 80)by(split;[exact Dom|intros a [L E];apply W;left;lia]).
assert(TxFrame:table_bindings_frame s t tx 72)by(split;[exact Dom|intros a [L E];apply W;right;lia]).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len (active_key_region bs pl rows n bo arr tx log builder) Sg).
unfold segment_apart in Away;apply W;lia. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr (N.le_refl _) ltac:(lia) Fit Dom Byte Bs TxFrame Keep)
as(B & T & Group).
split;[exists old,fresh;exact(conj B(conj T(conj Group Sep)))|].
exact(account_write_frame_lists s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr B T Group (account_write_header_frame s t tx Fit TxFrame)).
Qed.

Theorem catalog_snapshot_frame {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:
let buf:=block_key_address bs in
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
catalog_table_snapshot t hp bs pl rows n bo arr tx log builder segments records zones.
Proof.
intros buf Snap Lo End Fit Dom Byte W.
exact(proj1(catalog_snapshot_frame_with_write s t hp bs pl rows n bo arr tx log builder segments records zones Snap Lo End Fit Dom Byte W)).
Qed.
End Qz114e.

Module Qz114f.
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
Import Qzc01 Qz9d.
Import Qzdef Qz114d Qz10e4.
Import Qz114e Qz1136 Qz1104.
Import Qz111f Qz1147 Qz189.
Lemma catalog_relocated_table {F}(s t:state 64 F)hp top tab segments records zones r q:
catalog_directory s hp tab segments records zones ->catalog_separates_table segments records zones r ->
instance_ready t top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
catalog_separates_table(external_regions segments hp top) records zones q.
Proof.
intros Dir Sep (Base & W & Wide & Live) Addr Origin.
pose proof Dir as(P & Name & Floor & Bounds & I & [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->external_regions segments hp top b n)by(intros b n S;unfold external_regions;destruct(decide _);[left|];exact S).
assert(Old:forall p n,instance_segments r p n ->covers_list_region(external_regions segments hp top)p n /\outside_catalog records zones p n).
{ intros p n R;destruct(Sep p n R)as((b & len & S & L & H) & A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
assert(Header:b=table_address q /\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(Min' & Ak & An & Ao & E & Shape).
assert(L:exists pos,insertion_table_layout t(table_address q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _ (or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold external_regions;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+ intros ad A;destruct(Rows ad A)as(b' & n & S & L & U);specialize(Bounds b' n S);left;lia.
+ intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qz114f.

Module Qz1150.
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
Import Qz10ef Qz114b Qz114a Qz1144 Qz111f Qz1136 Qz1147 Qz1105 Qz1101 Qz1051 Qz17c Qz1103 Qz1104.
Import Qz114d Qz114f Qz114e.
Import Qz114c Qz10e4.
Theorem catalog_owned_record_set_snapshot {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_directory s hp directory segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall r,account_write_member s bs pl rows n bo arr tx log builder r ->table_address r<>tab ->account_write_member t bs pl rows n bo arr tx log builder r) /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->
contained_word b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(P & _).
destruct(catalog_owned_record_set_provenance s t hp directory segments records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run)
as(top & Grow & Progress & Final & os & fs & Bl & Tx & Group & Origin & Field & _ & Keep & KeepDirectory).
exists top,(external_regions segments hp top);split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
2:{ split;[|exact(conj Keep KeepDirectory)].
intros r Present Diff;destruct Present as(SlotR & h & xs & ys & X & Y & Gr & In).
pose proof G as(base & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & B & Y' & _ & Canon & _).
unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y' Canon X Y Gr)as(<- & <-).
exact(account_write_member_at_slot t top bs pl rows n bo arr tx log builder os fs r Bl Tx Group
(proj2(Origin old fresh B Y' Canon)r (in_or_app _ _ _ (or_intror In)) Diff) ltac:(congruence)). }
exists os,fs;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
destruct G as(h & old & fresh & H & Al & High & BsFit & TxFit & Bs & Ts & B & Y & ND & Before & Bounds).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
intros q In;destruct(proj1(Origin old fresh B Y Before)q In)as(r & R & Addr & Loc).
exact(catalog_relocated_table s t hp top directory segments records zones r q Dir (Sep old fresh B Y Before r R)(proj1(proj1 Group q In)) Addr Loc).
Qed.

Theorem catalog_record_set_snapshot {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_directory s hp directory segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall r,account_write_member s bs pl rows n bo arr tx log builder r ->table_address r<>tab ->account_write_member t bs pl rows n bo arr tx log builder r).
Proof.
intros owns Dir G Member Slot M T K V Fit Query Sep Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
destruct(catalog_owned_record_set_snapshot s t hp directory segments records zones bs pl rows n bo arr tx log builder
in_block row tab key value ret (fun _ _=>False) Dir G Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Sep Run)
as(top & more & Grow & Progress & Final & Snapshot & Account & _).
exists top,more;exact(conj Grow(conj Progress(conj Final(conj Snapshot Account)))).
Qed.
End Qz1150.

Module Qz1151.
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
Import Qz1144 Qz111f Qz1136 Qz114d Qz114e Qz10e4 Qz1150.
Import Qz114c Qzed2.
Theorem catalog_code_mark {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder:
mapped s ->catalog_directory s hp tab segments records zones ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros M Dir G Snapshot addr FitKey Addr Run;pose proof Dir as(P & Name & Floor & DB & I & Cat).
pose proof G as(h & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & Cut & (Slot & Width & _)).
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
assert(D:catalog_directory en hp tab segments records zones)by(exact(catalog_directory_same_frame s en hp tab segments records zones Entry Dir)).
assert(Snap:catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones).
{ change(catalog_table_snapshot(state_frame en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot. }
destruct(Snap)as(os & fs & B & Y & Group & Sep).
destruct(catalog_record_set_snapshot en fin hp tab segments records zones bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv D Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)
ltac:(intros h xs ys B' Y' Gr' a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto)
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep) Body)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(catalog_directory_same_frame fin t top tab more records zones Exit Final)|split]]].
- change(catalog_table_snapshot(state_frame t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- intros r Present;change(account_write_member(state_frame t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
+ change(account_write_member(state_frame en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
+ intro E.
pose proof(account_write_member_in_group s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)as InR.
assert(InI:List.In item fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Gr r (in_or_app _ _ _ (or_intror InR))))as R.
pose proof(proj1(proj1 Gr item (in_or_app _ _ _ (or_intror InI))))as I'.
pose proof(reusable_address_unique s hp hp r item (fresh_instance_is_reusable s hp r R)
(fresh_instance_is_reusable s hp item I') E)as ->.
pose proof(account_write_member_width s bs pl rows n bo arr tx log builder item Present);change(table_bytes item=52)in Width;lia.
Qed.
End Qz1151.

Module Qz1152.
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
Import Qze7 Qz10d0 Qz8f.
Theorem builder_index_allocation_returned_setter {F}storage(s t:state 64 F)rv:
let allocation:=index_record_alloc storage in
code s=guest_table ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists en fin value,reached allocation s setter en /\evaluate(setter,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin.
Proof.
intros allocation C Run;destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root allocation s) Run)
as(vs & alloc & ls & alloc_shape & v & mid & last & Args & Look & Enter & Get & Post & Tail & End & Clock).
lazymatch type of Tail with evaluate(_,?st)=_=>change(evaluate(index_fields storage,st)=(Some(panSem.Return rv),last))in Tail;
change(reached allocation s(index_fields storage)st)in Post end.
destruct storage;
cbn[index_fields allocated_index_fields function_body guestFn_idx_start_account
guestFn_idx_start_storage body]in Post,Tail.
all: repeat (let next:=fresh "u" in lazymatch type of Tail with evaluate(Seq ?p (Seq ?q ?rest),?st)=_=>
destruct(returning_sequence p (Seq q rest) st last rv eq_refl Tail)as(next & Step & Rest);
pose proof(reached_child _ _ _ _ _ _ Post (seq_right_run _ _ _ _ Step))as Next;
clear Tail Post Step;rename Next into Post,Rest into Tail end).
all: lazymatch type of Tail with evaluate(Seq ?call ?ret,?st)=_=>
destruct(returning_sequence call ret st last rv eq_refl Tail)as(next & Step & Return);
pose proof(reached_child _ _ _ _ _ _ Post (seq_left_run _ _ _))as Call end.
all: rewrite(return_state _ _ _ _ Return)in End.
all: destruct(returning_local_call _ _ None _ _ Step)as(p & l & rt & value & fin & E & Eval & Frame & _).
all: destruct E as(vals & A & L & Tick);rewrite(path_code _ _ C _ _ Call)in L;pose proof L as Original;lookup_merge_table_body L (function_body guestFn_htab_set).
all: eexists;exists fin,value;split;[|split;[exact Eval|exact(eq_trans End Frame)]].
all: eapply reached_child;[exact Call|eapply called_run;exists vals;split;[exact A|split;[rewrite(path_code _ _ C _ _ Call);exact Original|exact Tick]]].
Qed.
End Qz1152.

Module Qz1153.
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
Import Qz651.
Definition wrong_index_key(p:prog 64):=match p with
|Call _ f (_::Var Local k::_)|DecCall _ _ f (_::Var Local k::_) _=>named_setter f &&negb(bool_decide(k=strlit "kb"))
|Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Example fill_key_path_for storage:
local_path_check(strlit "kb")builder_fill_member (index_record_alloc storage)=true /\
forallb(excluded_entry wrong_index_key builder_fill_member)(functions guestAst)=true /\
excludes_site wrong_index_key builder_fill_member (index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.


Lemma index_fill_key_argument args site:
calls_here site(strlit "htab_set")args ->wrong_index_key site=false ->
exists dst tail,args=dst::Var Local(strlit "kb")::tail.
Proof.
intros Here;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
destruct args as[|dst [|key tail]];try discriminate;destruct key;try discriminate;destruct v;try discriminate;
cbn[wrong_index_key named_setter];intros Eq;apply Bool.negb_false_iff in Eq;apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem builder_allocation_setter_key {F}storage(s en:state 64 F)buf:
let allocation:=index_record_alloc storage in
code s=guest_table ->has_word s(strlit "kb")buf ->reached allocation s setter en ->has_word en(strlit "key")buf.
Proof.
intros allocation C KB At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1(proj2 (fill_key_path_for storage))) _ _ _ _ C (proj2(proj2 (fill_key_path_for storage))) Site)as Ok.
destruct(index_fill_key_argument args site Here Ok)as(dst & tail & ->).
assert(Mark:fill_setter_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(checked_local_at_site _ _ _ _ s fill_routines_no_setter C (proj1 (fill_key_path_for storage)) _ _ Site Mark)as Slot.
destruct Enter as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ Site)in Look.
destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & _ & Key & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval caller dst);[|discriminate Args].
change(eval caller(Var Local(strlit "kb")))with(FLOOKUP(locals caller)(strlit "kb"))in Args.
unfold has_word in KB;rewrite Slot,KB in Args;destruct(extra.OPT_MMAP(eval caller)tail);[injection Args as _ -> _|discriminate Args];exact Key.
Qed.
End Qz1153.

Module Qz1154.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3.
Import lemmas.
Import Qz102e Qz103a Qzd60 Qz6a4 Qz8c5 Qzc0c Qzc08 Qzc09 Qzc06 Qz4a Qz670 Qz10bf Qz6a5.
Open Scope N_scope.
Import Parameters.
Import Qzcb7 Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qz5ad.
Import Qz1 Qze1 Qz4f Qzd5f Qzd5a Qz18 Qz1e Qz159.
Import alignment.
Import Qz10ee Qz662.
Theorem returning_builder_index_set_bounded_width {F}(en z:state 64 F)hp r buf val rv owns:
let protected:=with_builder_buffer owns buf in
mapped en ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=60 ->instance_ready en hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")buf ->has_word en(strlit "value")val ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),z) ->
exists top arrays,heap_ptr_at z top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready z top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len a,protected b len ->contained_word b len a ->memory z a=memory en a.
Proof.
intros protected M H A Limit Width Ready Apart Bounds Align Fit T K V Run.
assert(Gr:instance_group en hp protected[r]).
{ split;[intros q [<-|[]];exact(conj Ready Apart)|intros q v [<-|[]] [<-|[]] Ne;congruence]. }
assert(Q:forall a,query_words buf(table_bytes r)a ->exists b len,other_segments protected ([]++[])b len /\contained_word b len a).
{ intros a KeyWord;destruct(builder_query_covered owns buf (table_bytes r) Width Align Fit a KeyWord)as(b & len & Region & In).
exists b,len;split;[left;exact Region|exact In]. }
destruct(set_group_member en z hp protected [] r [] buf val rv Gr
ltac:(constructor;[intros []|constructor]) Bounds Q ltac:(lia) H A Limit M T K V Run)
as(top & arrays & Hp & Al & Span & G & Kept).
destruct(proj1 G (replace_arrays r arrays)(or_introl eq_refl))as(New & Frame).
exists top,arrays;split;[exact Hp|split;[exact Al|split;[exact Span|split;[exact New|split;[exact Frame|split]]]]].
+ exact(group_member_array_origin en z hp top protected [] r [] arrays buf val rv Gr
ltac:(constructor;[intros []|constructor]) Bounds Q ltac:(lia) H A Limit M T K V Run G).
+ intros b len a O Cell;apply(Kept b len a);[left;exact O|exact Cell].
Qed.
End Qz1154.

Module Qz1155.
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
Import Qz10e8 Qz1152 Qz1153 Qz1154 Qzd5a Qz332 Qz602 Qz649.
Example index_set_heap_observer:
forallb(excluded_entry setter_header Qz332.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):
let allocation:=index_record_alloc storage in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
heap_in_range s ->reached allocation s setter en ->heap_in_range en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:releases_in_range_from allocation s 0).
{ intros p u args body ls sh w R;exact(source_release_marks initial M Base p u args body ls sh w (reached_trans _ _ _ _ _ _ Root R)). }
refine(generic_heap_observer allocation s 0 (path_code _ _ (proj1 M) _ _ Root)
(eq_trans(path_base_address _ _ _ _ Root) Base) Rel setter_header index_set_heap_observer Range ltac:(destruct storage;reflexivity) setter en At eq_refl (N.le_0_l _)).
Qed.



Example index_allocation_keeps_destination storage :
forallb(Qz17c.entry_ok (builder_index_name storage) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name storage) builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:
let allocation:=index_record_alloc storage in
let protected:=with_builder_buffer owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=60 ->instance_ready s hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->has_word s(strlit "kb")buf ->
FLOOKUP(globals s)(builder_index_name storage)=Some(ValWord(table_address r)) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready t top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->contained_word b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(builder_index_allocation_returned_setter storage s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source storage s en C Site)as(tab & key & val & Table & T & K & V).
rewrite(proj2(reached_keeps_key _ _ (proj1 (index_allocation_keeps_destination storage)) _ _ _ _ C (proj2 (index_allocation_keeps_destination storage)) Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key storage s en buf C KB Site)as Arg.
destruct(observed_output_floor table_set_entry_observer allocation s en setter (w2n hp)
setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Site eq_refl)as(h & Ptr & Grow & Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root (ex_intro _ hp(conj H(conj Low(conj Max A)))) Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow W eq_refl (reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site) _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len (or_intror(conj eq_refl eq_refl)) Seg)as Away.
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site a);unfold contained_word in Cell;unfold segment_apart in Away;lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns (path_mapped _ _ _ _ Ms Site) Ptr Al Limit Width Live Apart
ltac:(intros b len O;specialize(Bounds b len O);lia) Align Fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away & Origin & Words).
exists top,arrays;split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x (or_introl O) Cell).
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len (or_introl O));unfold contained_word in Cell;lia|exact Outside].
Qed.

Theorem index_allocation_updates_row_origin {F}(initial s t:state 64 F)hp r buf rv owns:
let protected:=with_builder_buffer owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
table_bytes r=28 ->instance_ready s hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->has_word s(strlit "kb")buf ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready t top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->contained_word b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
exact(builder_index_allocation_updates_row false initial s t hp r buf rv owns
M Base Root H A Low Max ltac:(lia) Ready Apart Bounds Align Fit KB Name Run).
Qed.
End Qz1155.

Module Qz1156.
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
Import Qzc01 Qz9d.
Import Qzdef Qz114d Qz10e4.
Import Qz114e Qz1136 Qz1104.
Import Qz114c.
Lemma catalog_table_after_growth {F}(s:state 64 F)hp r segments records zones more rs zs:
instance_ready s hp r ->catalog_separates_table segments records zones r ->
directory_growth hp segments records zones more rs zs ->catalog_separates_table more rs zs r.
Proof.
intros(Base & Width & Wide & Live) Sep (Ext & Records & Regions) b len W.
destruct(Sep b len W)as((p & n & P & L & H) & R & Z).
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len W)as(_ & _ & Bound).
split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply R;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer & j & Old & S)|Low];[exact(Z peer j q cap Old S)|right;lia].
Qed.
Theorem catalog_snapshot_after_growth {F}(s t:state 64 F)hp (stop:word 64)bs pl rows n bo arr tx log builder segments records zones more rs zs:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
directory_growth hp segments records zones more rs zs ->w2n hp<=w2n stop ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->
table_bindings_frame s t bs 80 ->table_bindings_frame s t tx 72 ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
catalog_table_snapshot t stop bs pl rows n bo arr tx log builder more rs zs /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros owns(old & fresh & Block & Tx & Group & Sep) Grow Larger BF TF Dom Byte Bs TxF Keep.
destruct(table_groups_data_frame s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group Larger BF TF Dom Byte Bs TxF
(Keep old fresh Block Tx Group))as(B & T & Gr).
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Gr|]]].
intros r In;exact(catalog_table_after_growth s hp r segments records zones more rs zs (proj1(proj1 Group r In))(Sep r In) Grow).
- exact(account_write_frame_lists s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group B T Gr (account_write_header_frame s t tx TF TxF)).
Qed.
End Qz1156.

Module Qz1157.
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
Import alignment.
Import Qzddb Qzd5b.
Import Parameters.
Import Qz102e Qz103a Qz1091 Qz629 Qz10bd Qz10ca Qz378 Qz2db Qz5be Qz17c Qz197 Qz455 Qz31e Qz2f2 Qzc54 Qz319 Qz63 Qz1e Qz31b Qz44f Qz7c1 Qz628 Qzccc Qzad2 Qz318 Qz6ad Qz5bf Qz1084 Qz10cb Qz55.
Import Qz10cc Qz1052 Qz107e Qz107b Qz10c7 Qz103b Qz10bf Qze97 Qz107a Qz104a.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz10e1 Qz10cd Qz632 Qz600.
Import Qz10e5 Qz10e7 Qze99 Qze98 Qze50 Qz1c7 Qz670 Qz17c.
Import Qz10e8 Qz1152 Qz1153 Qz1154 Qzd5a Qz332 Qz602 Qz649.
Import Qz1155 Qz10e9 Qz10eb.
Import Qz114b Qz114a Qz111f Qz1104 Qz1103 Qz1136 Qz1147 Qz1156 Qz114e Qz114d Qz114f Qz10e4.
Import Qz114c.
Definition separated_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r /\
catalog_separates_table segments records zones r.
Lemma separated_builder_index_active {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
separated_builder_index s bs pl rows n bo arr tx log region buf segments records zones ->
active_builder_index s bs pl rows n bo arr tx log region buf.
Proof.
intros Indexed hp old fresh H Bl Tx Group.
destruct(Indexed hp old fresh H Bl Tx Group)as(r & Key & W & O & R & Apart & Scratch & _).
exists r;exact(conj Key(conj W(conj O(conj R(conj Apart Scratch))))).
Qed.
Example fill_preserves_account_directory:
forallb(Qz17c.entry_ok (strlit "bal_accounts") builder_fill_member)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") builder_fill_member alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem catalog_index_allocation {F}(initial s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial alloc_body s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log region ->
separated_builder_index s bs pl rows n bo arr tx log region buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log region segments records zones ->
covers_list_region segments buf 64 ->outside_catalog records zones buf 64 ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log region more records zones /\
separated_builder_index t bs pl rows n bo arr tx log region buf more records zones /\retains_account_write s t bs pl rows n bo arr tx log region.
Proof.
intros region M Base Root Low Before Hi Align KB Group Index Dir Snapshot Covered (RecordAway & ListsAway) Run.
destruct Group as(h & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-.
destruct(Index hp old fresh (proj1 Dir) B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(pieces:=directory_read_piece s hp directory segments records zones).
set(pinned:=builder_protected_segments bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/pieces b len).
assert(Sep:apart_from(with_builder_buffer owns buf)r).
{ intros b k c len [[O|Piece]|O] Seg.
- exact(Apart b k c len O Seg).
- destruct(SeparatedRanges c len Seg)as(Cover & Rows & Lists).
exact(catalog_pieces_apart s hp directory segments records zones c len
(proj2(proj2(proj2(proj2(proj2 Dir))))) Cover Rows Lists b k Piece).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,with_builder_buffer owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b k Seg).
- exact(directory_piece_bounds s hp directory segments records zones Dir b k Piece).
- unfold sourceBase in Low;lia. }
destruct(index_allocation_updates_row_origin initial s t hp r buf rv owns M Base Root (proj1 Dir) A ltac:(lia) Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia) KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Growth:directory_growth hp segments records zones more records zones).
{ split;[|split;[auto|intros b len Q;left;exact Q]].
intros b len S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]. }
assert(GoalDir:catalog_directory t top directory more records zones).
{ refine(catalog_directory_piece_frame s t hp top directory segments more records zones Dir (path_mapped _ _ _ _ M Root) D Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_account_directory) _ _ Run) _).
intros b len Piece a Cell;apply(Words b len a);[right;exact Piece|exact Cell|].
pose proof(catalog_pieces_apart s hp directory segments records zones buf 64
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered RecordAway ListsAway b len Piece)as Out.
unfold contained_word in Cell;unfold segment_apart in Out;lia. }
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x [Bcell|[Tcell|(q & b & k & In & Seg & Cell)]].
- apply(Words (n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold contained_word in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold contained_word in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold withdrawal_block_regions,region;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(Kept:catalog_table_snapshot t top bs pl rows n bo arr tx log region more records zones /\retains_account_write s t bs pl rows n bo arr tx log region).
{ refine(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log region segments records zones more records zones Snapshot Growth
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D Byte _ _ _).
- split;[exact D|intros a C;apply Keep;left;exact C].
- split;[exact D|intros a C;apply Keep;right;left;exact C].
- intros xs ys X Y All q b len a In Seg Cell.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto. }
exists top,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact GoalDir|split;[exact(proj1 Kept)|split;[|exact(proj2 Kept)]]]]].

intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists s t bs tx hp top _ old fresh xs ys ltac:(lia) TL (proj1 Span) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(replace_arrays r arrays);split.
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Global.
- split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+ intros b len c k O Seg;exact(Away b len c k (or_introl(or_introl O)) Seg).
+ intros b len c k O Seg;exact(Away b len c k (or_intror O) Seg).
+ exact(catalog_relocated_table s t hp top directory segments records zones r (replace_arrays r arrays) Dir SeparatedRanges New eq_refl Origin).
Qed.
End Qz1157.

Module Qz1158.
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
Import Qz1157 Qz54.
Theorem separated_storage_key_index_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_builder_index t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qzdef.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz1158.

Module Qz1159.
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
Import Qz10e9 Qz10eb Qz107e.
Import Qz1157 Qz54.
Lemma separated_builder_index_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_builder_index t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(separated_builder_index(state_frame t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.

Theorem separated_index_key_piece {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log segments records zones:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
separated_builder_index s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf segments records zones ->
evaluate(p,s)=(None,t) ->separated_builder_index t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf segments records zones.
Proof.
intros Piece M K Low Hi Group Index Run.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr (BuilderKeyBuffer buf) tx buf eq_refl Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Same,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Same|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Scratch buf 64 b len (conj eq_refl eq_refl) Seg).
unfold segment_apart in *;unfold contained_word in Cell;lia.
Qed.
End Qz1159.

Module Qz115a.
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

Import Qz1157 Qz114d Qz1104.
Theorem catalog_index_owned_set_origin {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_builder_index t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>instance_segments r b len \/external b len).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k [Segment|Other] Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len (or_intror(or_intror(ex_intro _ item(conj In Field)))) Segment)as Separate'.
unfold segment_apart in *;tauto. }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(exact(run_keeps_key _ _ (proj1 fill_preserves_builder_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run)).
assert(ReadyAtExit:instance_ready t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x (or_intror(or_introl Seg)) Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- destruct(proj2(proj1 Full q In)c k b len (or_intror(or_introl Seg)) Sq);unfold segment_apart;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.

Theorem catalog_index_owned_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_builder_index t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
exact(proj1(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run)).
Qed.

Theorem catalog_index_peer_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_builder_index t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(catalog_index_owned_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False) G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End Qz115a.

Module Qz115b.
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
Import Qz1144 Qz111f Qz1136 Qz114d Qz114e Qz10e4 Qz1150.
Import Qz1157 Qz1159 Qz115a.
Theorem catalog_index_code_mark {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
separated_builder_index t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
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
assert(Ie:separated_builder_index en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(separated_builder_index_same_frame s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(separated_builder_index_same_frame fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(catalog_index_peer_set en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) _ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End Qz115b.

Module Qz115c.
Import Qz8b7.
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
Import Qz1147 Qz1144 Qz111f Qz1136 Qz10ff Qz1104 Qzbfc.
Import Qz1148 Qz1151 Qz114e.
Import Qz1158 Qz1157 Qz115b.
Import Qz114c Qzd5e Qzd5d.
Theorem catalog_indexed_get_code_keeps_older {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_builder_index x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(fun _ _ _=>eq_refl))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier).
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
-- intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E).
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
-- intros a L E.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem catalog_indexed_get_code {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
destruct(catalog_indexed_get_code_keeps_older s t hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv
M Dir G Index Snapshot Sk Lo End Early Covered Away Run)as(top & more & Span & Growth & Final & Tables & Stable & Ix & Write & _).
exists top,more;exact(conj Span(conj Growth(conj Final(conj Tables(conj Stable(conj Ix Write)))))).
Qed.
End Qz115c.

Module Qz115d.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qze7 Qz3b7 Qz32a Qz627.
Definition removal_args (storage:bool):list(exp 64):=if storage then
[RField 1(loc "sl");Const(n2w 40);loc "idx"] else
[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"].
Definition removal_call storage:=Call(Some(None,None))(strlit "bal_list_remove_idx")(removal_args storage).
Definition removal_head(p:prog 64):=match p with
|Dec n _ _ (Dec ptr _ _ (Dec i _ _ (Seq(While _ (Seq(If _ (Seq(If _ (Call _ f _) _) _) _) _) ) (panLang.Return _))))=>
bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "memcpy")
|_=>false end.
Definition remove_name(f:funname):=bool_decide(f=strlit "bal_list_remove_idx").
Example removal_callers_checked:
forallb(declaration_origin removal_head remove_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent removal_head(fun _=>false))(fun _=>true))(functions guestAst)=true /\
(guest_sites(Qz3b7.invokes_name(strlit "bal_list_remove_idx"))system_incorporate_call=
[removal_call true;removal_call false] \/guest_sites(Qz3b7.invokes_name(strlit "bal_list_remove_idx"))system_incorporate_call=[removal_call false;removal_call true]).
Proof. vm_compute;split;[reflexivity|split;[reflexivity|first[left;reflexivity|right;reflexivity]]]. Qed.
End Qz115d.

Module Qz115e.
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
Import Qz115d Qze7 Qz656 Qz3b8 Qz67c Qz67e Qz1e Qz5ff Qz81 Qze1 Qz5 Qz3 Qz1 Qz682 Qz54.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition removal_row (storage:bool):=if storage then strlit "sl" else strlit "m".
Definition removal_table (storage:bool):exp 64:=if storage then loc "t" else Var Global(strlit "bal_accounts").
Definition removal_key (storage:bool):exp 64:=if storage then loc "slot" else loc "addr".
Definition removal_return:prog 64:=panLang.Return(Const(n2w 0)).
Definition removal_guard storage:=If(Cmp Equal(RField 0(Var Local(removal_row storage)))(Const(n2w 0)))removal_return Skip.
Definition removal_after(storage:bool):=if storage then
Seq(If(Cmp Equal(panLang.Load One(Op Add[RField 1(loc "sl");Const(n2w 8)]))(Const(n2w 0)))
(Call(Some(None,None))(strlit "htab_del")[loc "t";loc "slot"])Skip)removal_return else removal_return.
Definition removal_tail storage:=Seq(removal_call storage)(removal_after storage).
Definition removal_choice storage:=Seq(removal_guard storage)(removal_tail storage).
Definition removal_lookup storage:=DecCall(removal_row storage)(Comb[One;One])(strlit "htab_get")[removal_table storage;removal_key storage](removal_choice storage).
Definition removal_route:=[binding_tail;seq_second;seq_first].
Definition removal_mark storage (p:prog 64):=match p with
|Call _ f [panLang.Load _ _;_;_]=>negb storage &&bool_decide(f=strlit "bal_list_remove_idx")
|Call _ f [RField _ _;_;_]=>storage &&bool_decide(f=strlit "bal_list_remove_idx")
|_=>false end.
Example removal_route_checked storage:unique_route removal_route (removal_mark storage)(removal_lookup storage)(removal_call storage) /\scope_route removal_route (removal_mark storage) system_incorporate_call.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.
End Qz115e.

Module Qz115f.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qze7 Qz3b7 Qz32a Qz627.
Import Qz115d Qz115e Qz10bd.
Import Qz44a Qze1 Qze3 Qz111d Qz111c.
Definition directory_lookup_mark(p:prog 64):=match p with
|DecCall _ _ f [Var Global tab;Var Local arg] _=>bool_decide(f=strlit "htab_get" /\tab=strlit "bal_accounts" /\arg=strlit "addr")
|_=>false end.
Definition directory_below f:=vector_member f &&negb(existsb(fun k=>bool_decide(k=f))(strlit "bal_ensure_account"::vector_names)).
Example directory_lookup_excluded:forallb(excluded_entry directory_lookup_mark directory_below)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma lookup_only_at_entry {F} dst sh args tail(s t:state 64 F) q:
code s=guest_table ->excludes_site directory_lookup_mark directory_below tail=true ->
reached(DecCall dst sh(strlit "htab_get")args tail)s q t ->directory_lookup_mark q=true ->t=s.
Proof.
intros C Safe At Mark;destruct(reach_first _ _ _ _ At)as[(_ & E)|(p & u & Edge & More)];[congruence|].
assert(Cu:code u=guest_table)by(eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
assert(X:excludes_site directory_lookup_mark directory_below p=true).
{ inversion Edge;subst;[eapply excluded_body;[exact directory_lookup_excluded|exact C|eassumption|reflexivity]|assumption]. }
pose proof(excluded_reach _ _ directory_lookup_excluded _ _ _ _ Cu X More);congruence.
Qed.
Definition first_tail(p:prog 64):=match p with DecCall _ _ _ _ next=>next|_=>Skip end.
Local Abbreviation ensure := (function_body guestFn_bal_ensure_account).
Lemma vector_directory_frame {F} root(s t:state 64 F) q key:
List.In root vector_bodies ->code s=guest_table ->has_word s(strlit "addr")key ->
reached root s q t ->(q=ensure \/q=removal_lookup false) ->
state_frame t=state_frame s /\has_word t(strlit "addr")key.
Proof.
intros V C Key At Which.
assert(Mark:directory_lookup_mark q=true)by(destruct Which as[->| ->];reflexivity).
assert(Tail:excludes_site directory_lookup_mark directory_below(first_tail root)=true)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
assert(Entry:root=removal_lookup false \/root=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](first_tail root))
by(destruct V as[<-|[<-|[<-|[<-|[]]]]];first[left;reflexivity|right;reflexivity]).
destruct Entry as[->|R].
- assert(E:t=s)by(eapply lookup_only_at_entry;[exact C|exact Tail|exact At|exact Mark]);subst;auto.
- remember(first_tail root)as tail;clear Heqtail;subst root.
destruct(reach_first _ _ _ _ At)as[(E & _)|(p & u & Edge & More)];[subst q;discriminate Mark|].
assert(Cu:code u=guest_table)by(eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
inversion Edge;subst.
+ match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vals & Args & Look & Tick)end.
change(extra.OPT_MMAP(eval s)[loc "addr"]=Some vals)in Args;cbn [extra.OPT_MMAP]in Args;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(ensure,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of More with reached (DecCall ?dst ?sh _ ?args ?body) ?en _ _=>assert(E:t=en)by(exact(lookup_only_at_entry dst sh args body en t q Cu eq_refl More Mark))end;subst t;split;reflexivity.
+ pose proof(excluded_reach _ _ directory_lookup_excluded _ _ _ _ Cu Tail More);congruence.
Qed.
End Qz115f.

Module Qz1160.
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
Import Qz111a Qz1113 Qz318 Qz31f Qz378 Qz1045.
Import Qz111b Qz111c.
Import Qz111d Qz115f Qz10bd Qz115e.
Theorem directory_at_vector_entry {F} root(s t:state 64 F) q frame:
List.In root vector_bodies ->code s=guest_table ->framed_directory_entry s frame ->reached root s q t ->
(q=function_body guestFn_bal_ensure_account \/q=removal_lookup false) ->framed_directory_entry t frame.
Proof.
intros V C (hp & tab & key & segments & regions & H & A & Hi & Lo & Name & Key & I & Bounds & Query & Fit & Bound & Away & Coverage) At Which.
destruct(vector_directory_frame root s t q key V C Key At Which)as(Fr & K).
exists hp,tab,key,segments,regions;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Hi|split;[exact Lo|split]]]].
- change(FLOOKUP(globals(state_frame t))(strlit "bal_accounts")=Some(ValWord tab));rewrite Fr;exact Name.
- split;[exact K|split;[change(builder_index(state_frame t)hp tab 20 24 segments(fun u=>resident_account_lists u regions));rewrite Fr;exact I|]].
exact(conj Bounds(conj Query(conj Fit(conj Bound(conj Away Coverage))))).
Qed.
End Qz1160.

Module Qz1161.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qz16 Qz1114 Qz189 Qz152.
Import Qz10f9.
Import Qz1c Qze7 Qz10fd.
Import Qz64.
Import Qz656 Qz3b8 Qz67c Qz1e.
Import Qz1089 Qz1c4 Qz362.
Definition nonce_list_entry:=Dec(strlit "l")One(header_load(strlit "ad")24)nonce_count_entry.
Definition nonce_route:=[binding_tail;declaration_tail].
Definition nonce_count_mark(p:prog 64):=match p with
|Dec n _ _ (Dec ptr _ _ (Dec i _ _ (Seq(While _ _) (DecCall _ _ f [Var Local _;Const sz] _))))=>
bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "lst_push" /\w2n sz=16)
|_=>false end.
Example nonce_route_checked:unique_route nonce_route nonce_count_mark(function_body guestFn_add_nonce_change)nonce_count_entry /\scope_route nonce_route nonce_count_mark system_incorporate_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1161.

Module Qz1162.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qz16 Qz1114 Qz189 Qz152.
Import Qz10f9.
Import Qz1c Qze7 Qz10fd.
Import Qz64.
Import Qz656 Qz3b8 Qz67c Qz1e.
Import Qz1089 Qz1c4 Qz362.
Import Qz1161 Qz10bd.
Theorem vector_nonce_account_origin {F} root(start before caller:state 64 F)l:
List.In root vector_bodies ->code start=guest_table ->reached Qz1e.entry_call start root before ->
reached root before nonce_count_entry caller ->has_word caller(strlit "l")l ->
exists en fin ad,reached root before(function_body guestFn_bal_ensure_account)en /\
evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ad)),fin) /\
state_frame caller=state_frame fin /\gas_cell fin ad 24=Word l.
Proof.
intros V C Enter Here L.
assert(Scope:scope_route nonce_route nonce_count_mark root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(recover_scoped_route _ _ _ _ _ _ _ _ (proj1 nonce_route_checked)Scope C Enter Here)
as(x & X & p & a & D & Bind & q & b & E & DecStep & Id & End).
change(Some nonce_list_entry=Some p)in D;injection D as <-.
change(Some nonce_count_entry=Some q)in E;injection E as <-;subst b.
unfold nonce_list_entry in DecStep;inversion DecStep;subst.
match goal with H:eval _ _=Some ?v |- _=>unfold has_word in L;cbn [set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;change(Some v=Some(ValWord l))in L;injection L as -> end.
change(child_run (DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]nonce_list_entry)x nonce_list_entry a)in Bind.
inversion Bind;subst.
all:match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof H as Ent;destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(path_code _ _ (path_code _ _ C _ _ Enter) _ _ X)in Look end.
all:assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity);rewrite Decl in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- discriminate Look.
- injection Look as <- _ Ty;destruct val as[[ad]| |];try discriminate Ty.
match goal with H:eval ?u _=Some(ValWord l) |- _=>destruct(local_field_pointer u (strlit "ad") 24 l H)as(other & A & Slot) end.
unfold has_word in A;cbn [set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE in A;injection A as <-.
eexists _,_,_;split;[eapply reached_child;[exact X|eapply bound_run;exact Ent]|split;[eassumption|split;[reflexivity|exact Slot]]].
Qed.
End Qz1162.

Module Qz1163.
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
Import Qz111a Qz1113 Qz318 Qz31f Qz378 Qz1045.
Import Qz111c Qz1162 Qz10bd Qz1089.
Theorem resident_vector_nonce {F} root(start before:state 64 F) frame:
List.In root vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root before ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
forall u l,reached root before nonce_count_entry u ->has_word u(strlit "l")l ->forall h,heap_ptr_at u h ->nonce_scan_layout u l h frame.
Proof.
intros Root M B Enter Directory u l At L h Ptr.
destruct(vector_nonce_account_origin root start before u l Root (proj1 M) Enter At L)
as(en & fin & ad & Here & Run & Fr & Slot).
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(ensure_resident_account start en fin hp accounts key ad segments residents M B (reached_trans _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & P & Align & Room & Ext & Sized & Index & (_ & Nonce & _) & G).
assert(P':heap_ptr_at u next)by(change(heap_ptr_at(state_frame u)next);rewrite Fr;exact P).
unfold heap_ptr_at in Ptr,P';rewrite Ptr in P';injection P' as <-.
destruct(resident_list_at_use fin regions ad 24 16 l h frame Nonce Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists data,n,cap;change(builder_list_layout(state_frame u)l data h n cap 16 frame);rewrite Fr;exact Layout.
Qed.
End Qz1163.

Module Qz1164.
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
Import Qz110e Qz1085 Qz1086.
Import Qz110f Qz108e Qze6.
Import Qz31e Qz1110 Qz3b7 Qz32a Qz318 Qz31f Qz5ff Qz600.
Import Qz1111 Qz10bd Qz1113.
Definition storage_upsert(p:prog 64):=match p with
|DecCall _ _ f [Var Local _;_;_] _=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Example storage_upsert_closed:forallb(excluded_entry storage_upsert vector_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma vector_upsert_root root:List.In root vector_bodies ->
excludes_site(disallowed_parent upsert_head(fun _=>false))(fun _=>true)root=true /\upsert_head root=false /\
excludes_site storage_upsert vector_member root=true /\
List.Forall(fun p=>exists kind,p=row_update kind)(collect_sites(Qz3b7.invokes_name(strlit "lst_upsert_idx"))root).
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;
repeat constructor;first[exists BalanceRow;reflexivity|exists CodeRow;reflexivity].
Qed.
Theorem vector_upsert_caller {F} root(before en:state 64 F)l:
List.In root vector_bodies ->code before=guest_table ->reached root before(function_body guestFn_lst_upsert_idx)en ->has_word en(strlit "l")l ->
exists kind caller,reached root before(row_update kind)caller /\eval caller(row_list kind)=Some(ValWord l) /\
has_word en(strlit "esz")(n2w(row_width kind)) /\state_frame en=state_frame caller /\kind<>StorageRow.
Proof.
intros Root C At L;pose proof(vector_upsert_root _ Root)as(Safe & Off & NoStorage & Sites);destruct upsert_entry_checked as(D & Parents).
destruct(reached_incoming upsert_head (fun _=>false) upsert_name D Parents root before en _ C Safe Off At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qz3b7.invokes_name(strlit "lst_upsert_idx")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C Visit Mark)as Member.
assert(Kind:exists kind,site=row_update kind).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Sites;exact(Sites site Own).
- assert(All:List.In site(guest_sites(Qz3b7.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call))by(apply in_or_app;right;exact Global).
pose proof upsert_calls_checked as AllKinds;rewrite List.Forall_forall in AllKinds;exact(AllKinds site All). }
destruct Kind as(kind & ->).
assert(K:kind<>StorageRow)by(intro E;subst kind;pose proof(excluded_reach storage_upsert vector_member storage_upsert_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs).
change(strlit "lst_upsert_idx"=strlit "lst_upsert_idx" /\[row_list kind;Const(n2w(row_width kind));loc "idx"]=args)in Here;destruct Here as[_ <-].
cbn [extra.OPT_MMAP]in A;destruct(eval caller(row_list kind))as[v|]eqn:Arg in A;[|discriminate A];destruct(eval caller(loc "idx"))as[idx|]in A;[injection A as <-|discriminate A].
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
change(Some v=Some(ValWord l))in L;injection L as ->.
exists kind,caller;repeat split;try assumption;reflexivity.
Qed.
End Qz1164.

Module Qz1165.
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
Import Qz110e Qz1085 Qz1086.
Import Qz110f Qz108e Qze6.
Import Qz31e Qz1110 Qz3b7 Qz32a Qz318 Qz31f Qz5ff Qz600.
Import Qz1111 Qz10bd Qz1113.
Import Qz1164 Qz111c Qz1112 Qz1e Qz2ac.
Theorem resident_vector_upsert {F} root(start before:state 64 F) frame:
List.In root vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root before ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
forall width,width=24 \/width=40 ->forall u l,reached root before(function_body guestFn_lst_upsert_idx)u ->
has_word u(strlit "l")l ->has_word u(strlit "esz")(n2w width) ->forall hp,heap_ptr_at u hp ->
exists data count cap,builder_list_layout u l data hp count cap width frame.
Proof.
intros Root M B Enter Directory width Width u l Here L W hp Ptr.
destruct(vector_upsert_caller root before u l Root (proj1(path_mapped _ _ _ _ M Enter)) Here L)
as(kind & caller & At & Arg & Size & Fr & Kind).
assert(Eq:width=row_width kind).
{ unfold has_word in W,Size;rewrite W in Size;injection Size as E;destruct Width as[->| ->];destruct kind;try reflexivity;discriminate E. }
subst width;assert(Safe:excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true /\account_upsert root=false)
by(destruct Root as[<-|[<-|[<-|[<-|[]]]]];split;reflexivity).
pose proof(row_list_source kind caller l Arg)as Src.
destruct kind;[| |contradiction];destruct Src as(ad & Ad & Slot).
- destruct(resident_account_row_layout root start before caller (row_update BalanceRow) frame ad 16 40 l M B Enter (proj1 Safe)(proj2 Safe) Directory At eq_refl Ad (or_introl(conj eq_refl eq_refl)) Slot) as(h & data & n & cap & P & Order & Layout).
assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Fr;exact P);unfold heap_ptr_at in Ptr,P';rewrite Ptr in P';injection P' as <-;exists data,n,cap;change(builder_list_layout(state_frame u) l data hp n cap 40 frame);rewrite Fr;exact Layout.
- destruct(resident_account_row_layout root start before caller (row_update CodeRow) frame ad 32 24 l M B Enter (proj1 Safe)(proj2 Safe) Directory At eq_refl Ad (or_intror(conj eq_refl eq_refl)) Slot) as(h & data & n & cap & P & Order & Layout).
all:assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Fr;exact P);
unfold heap_ptr_at in Ptr,P';rewrite Ptr in P';injection P' as <-;
exists data,n,cap;change(builder_list_layout(state_frame u) l data hp n cap 24 frame);rewrite Fr;exact Layout.
Qed.
End Qz1165.

Module Qz1166.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz10bd Qz10ca Qz10c0 Qz103a Qz1091 Qz1045 Qz1048 Qz1089 Qz1090 Qz1114 Qz600 Qz5bf Qz1 Qz18 Qz2ac Qz5 Qz3 Qz81 Qze1 Qze3 Qz378 Qz4f Qz159.
Open Scope N_scope.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz10bf Qze97 Qzc08.
Import Parameters.
Import Qz628 Qz111d Qz111c Qz1163 Qz1165 Qz1e Qz600 Qz5be Qz1084 Qz108a Qz108b Qz108c Qz1085 Qz1086 Qz629 Qz10bc.
Theorem directory_vector_change {F}(start b u z:state 64 F) frame f(vs:list(panSem.v 64)) cmd ls rt rv hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start builder_incorporation_call b ->
List.In f vector_names ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->reached builder_incorporation_call b cmd u ->
heap_ptr_at u hp ->w2n hp<=w2n heap_limit ->
(forall en,reached cmd u(function_body guestFn_bal_ensure_account)en ->framed_directory_entry en frame) ->
(forall en,reached cmd u(function_body guestFn_bal_list_remove_idx)en ->removal_list_layout en frame) ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M B Enter Names Look At H Hi Directory Remove Run.
pose proof(path_mapped _ _ _ _ M Enter)as Mb;pose proof(path_mapped _ _ _ _ Mb At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
assert(V:List.In cmd vector_bodies).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];cbn[vector_bodies map List.In];tauto. }
assert(Read:forall en,reached cmd u(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame)
by(intros en Here;apply framed_directory_readable;apply Directory;assumption).
assert(Ensure:forall en fin ret,reached cmd u(function_body guestFn_bal_ensure_account)en ->evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return ret),fin) ->forall a,cells frame a ->memory fin a=memory en a).
{ intros en fin ret Here;exact(account_setup_frame start en fin frame ret M B (reached_trans _ _ _ _ _ _ Root Here)(Directory en Here)). }
destruct(vector_body_facts cmd V)as(_ & _ & _ & Safe & _).
assert(Floor:forall q en,reached cmd u q en ->builder_list_observer q=true ->exists h,heap_ptr_at en h /\w2n hp<=w2n h<=w2n heap_limit).
{ intros q en Here Obs;exact(observed_output_floor builder_list_observer cmd u en q (w2n hp) builder_list_observed (proj1 Mu) Safe (ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Here Obs). }
assert(Push:forall width,width=24 \/width=40 ->forall en fin ret l idx,reached cmd u(function_body guestFn_lst_upsert_idx)en ->
has_word en(strlit "l")l ->has_word en(strlit "idx")idx ->has_word en(strlit "esz")(n2w width) ->evaluate(function_body guestFn_lst_upsert_idx,en)=(Some(panSem.Return ret),fin) ->upsert_cell_result en fin width frame ret).
{ intros width W en fin ret l idx Here L I Size Eval;destruct(Floor _ en Here eq_refl)as(h & Ptr & Grow & Top).
destruct(resident_vector_upsert cmd start u frame V M B Root Read width W en l Here L Size h Ptr)as(d & n & cap & Layout).
exact(builder_upsert_slot en fin l d h n cap width frame idx ret (path_mapped _ _ _ _ Mu Here) Ptr Top L Size I Layout Eval). }
assert(Nonce:forall en l,reached cmd u nonce_count_entry en ->has_word en(strlit "l")l ->exists h,heap_ptr_at en h /\w2n h<=w2n heap_limit /\nonce_scan_layout en l h frame).
{ intros en l Here L;destruct(Floor _ en Here eq_refl)as(h & Ptr & Grow & Top);exists h;exact(conj Ptr(conj Top(resident_vector_nonce cmd start u frame V M B Root Read en l Here L h Ptr))). }
pose proof(reached_root cmd u)as Self;destruct Names as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Look (function_body guestFn_add_balance_change).
destruct(reached_balance_change_values b u (proj1 Mb) At)as(payload & Value & Shape).
exact(builder_change_balance _ u u z frame payload rv (proj1 Mu) Self Value Shape Ensure (Push 40 (or_intror eq_refl)) Run).
- lookup_merge_table_body Look (function_body guestFn_add_nonce_change).
destruct(reached_nonce_change_values b u (proj1 Mb) At)as(idx & val & Id & N).
exact(builder_change_nonce _ u u z frame idx val rv Mu Self Id N Ensure Nonce Run).
- lookup_merge_table_body Look (function_body guestFn_add_code_change).
destruct(reached_code_change_values b u (proj1 Mb) At)as(c & n & C & Nn).
exact(builder_change_code _ u u z frame c n rv (proj1 Mu) Self C Nn Ensure (Push 24 (or_introl eq_refl)) Run).
- lookup_merge_table_body Look (function_body guestFn_bal_remove_change).
refine(builder_removal_frames _ u z frame rv (or_introl eq_refl) (proj1 Mu) Remove _ Run).
intros en fin Here;exact(False_rect _ (vector_no_delete _ u en V (proj1 Mu) Here)).
Qed.
End Qz1166.

Module Qz1167.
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
Import Qz115d Qze7 Qz656 Qz3b8 Qz67c Qz67e Qz1e Qz5ff Qz81 Qze1 Qz5 Qz3 Qz1 Qz682 Qz54.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz115e Qz4f9.
Lemma removal_seq_first {F} p q (s t:state 64 F):q<>p ->child_run(Seq p q)s p t ->s=t.
Proof. intros Other E;inversion E;subst;congruence. Qed.
Lemma removal_seq_second {F} p q (s t:state 64 F):p<>q ->child_run(Seq p q)s q t ->evaluate(p,s)=(None,t).
Proof. intros Other E;inversion E;subst;congruence. Qed.
Theorem scoped_removal_lookup {F} root storage(start before caller:state 64 F)ptr:
scope_route removal_route (removal_mark storage) root ->code start=guest_table ->reached Qz1e.entry_call start root before ->
reached root before(removal_call storage)caller ->eval caller(RField 1(Var Local(removal_row storage)))=Some(ValWord ptr) ->
exists x en ret tab key,reached root before(removal_lookup storage)x /\
eval x(removal_table storage)=Some(ValWord tab) /\eval x(removal_key storage)=Some(ValWord key) /\
reached root before(function_body guestFn_htab_get)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\state_frame en=state_frame x /\
evaluate(function_body guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),ret) /\state_frame caller=state_frame x.
Proof.
intros Scope C Enter Here Read.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ (proj1(removal_route_checked storage))Scope C Enter Here)
as(x & X & p & a & D & Bind & q & b & E & SeqStep & j & c & J & LeftStep & Id & End).
change(Some(removal_choice storage)=Some p)in D;injection D as <-.
change(Some(removal_tail storage)=Some q)in E;injection E as <-.
change(Some(removal_call storage)=Some j)in J;injection J as <-;subst c.
pose proof(removal_seq_first (removal_call storage)(removal_after storage) _ _ ltac:(intro Eq;destruct storage;discriminate Eq) LeftStep)as Same;subst b.
pose proof(removal_seq_second (removal_guard storage)(removal_tail storage) _ _ ltac:(discriminate) SeqStep)as GuardRun.
pose proof(path_code _ _ (path_code _ _ C _ _ Enter) _ _ X)as Cx.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ x a (proj1(removal_route_checked storage)) Cx Bind)
as(body & ls & rt & val & u & Ent & Get & ->).
pose proof Ent as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite Cx,get_decl in Look.
cbn [extra.OPT_MMAP]in Args;destruct(eval x(removal_table storage))as[tv|]eqn:T in Args;[|discriminate Args];destruct(eval x(removal_key storage))as[kv|]eqn:K in Args;[injection Args as <-|discriminate Args].
destruct(_ && _)%bool eqn:B in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in B as(_ & S);apply bool_decide_spec in S;inversion S as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky _];subst.
destruct tv as[[tab]| |];try discriminate Ty;destruct kv as[[key]| |];try discriminate Ky.
lazymatch type of Get with evaluate(_,?en)=_=>set(get:=en)in * end.
lazymatch type of GuardRun with evaluate(_,?choice)=_=>set(bound:=choice)in * end.
assert(Row:FLOOKUP(locals bound)(removal_row storage)=Some val)by(unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence);
destruct(lookup_return_value get u val Get)as[Missing|(st & v & Site & Value & Hit)];
rewrite evaluate_eqn in GuardRun;cbn [removal_guard evaluate_body eval]in GuardRun;rewrite Row in GuardRun.
+ rewrite Missing in GuardRun;change(evaluate(removal_return,bound)=(None,caller))in GuardRun.
unfold removal_return in GuardRun;rewrite(evaluate_eqn(panLang.Return _))in GuardRun;discriminate GuardRun.
+ rewrite Hit in GuardRun;change(evaluate(Skip,bound)=(None,caller))in GuardRun;rewrite evaluate_eqn in GuardRun;injection GuardRun as <-.
rewrite Hit in Row.
cbn [eval]in Read;rewrite Row in Read;change(Some v=Some(ValWord ptr))in Read;injection Read as ->.
rewrite Hit in *;exists x,get,u,tab,key;split;[exact X|split;[exact T|split;[exact K|split;[eapply reached_child;[exact X|unfold removal_lookup;eapply bound_run;exact Ent]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[eassumption|]]]].
exact(get_return_frame get u _ (path_code _ _ (path_code _ _ C _ _ Enter) _ _ X) ltac:(eassumption)).
Qed.
End Qz1167.

Module Qz1168.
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
Import Qze7 Qz5 Qz3 Qz81 Qze1 Qz1 Qz3b7 Qz32a Qz31f Qz318 Qz31e Qz5ff.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Definition account_change_head(p:prog 64):=match p with
|DecCall _ _ f _ (Seq(If _ _ _) (Seq(Call _ g _) (panLang.Return _)))=>bool_decide(f=strlit "htab_get" /\g=strlit "bal_list_remove_idx")
|_=>false end.
Definition change_name(f:funname):=bool_decide(f=strlit "bal_remove_change").
Definition change_field off width:=(off=16 /\width=40) \/(off=24 /\width=16) \/(off=32 /\width=24).
Example change_origins:forallb(declaration_origin account_change_head change_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent account_change_head(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example change_calls:guest_sites(Qz3b7.invokes_name(strlit "bal_remove_change"))system_incorporate_call=
[account_change_call 16 40;account_change_call 24 16;account_change_call 32 24].
Proof. vm_compute;reflexivity. Qed.
Theorem account_change_field {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_bal_remove_change)en ->
exists off width,change_field off width /\has_word en(strlit "which")(n2w off) /\has_word en(strlit "esz")(n2w width).
Proof.
intros C At;destruct change_origins as(D & Parents).
destruct(reached_incoming account_change_head (fun _=>false) change_name D Parents system_incorporate_call before en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qz3b7.invokes_name(strlit "bal_remove_change")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C Visit Mark)as Member;rewrite change_calls in Member.
assert(Caller:exists off width,change_field off width /\site=account_change_call off width).
{ destruct Member as[<-|[<-|[<-|[]]]];[exists 16,40|exists 24,16|exists 32,24];unfold change_field;intuition. }
destruct Caller as(off & width & Shape & ->);change(strlit "bal_remove_change"=strlit "bal_remove_change" /\account_change_args off width=args)in Here;destruct Here as[_ <-].
assert(Decl:FLOOKUP guest_table(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
cbn [account_change_args extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals caller)(strlit "addr"))in A;[|discriminate A];destruct(FLOOKUP(locals caller)(strlit "idx"))in A;[injection A as <-|discriminate A].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
exists off,width;split;[exact Shape|split;reflexivity].
Qed.
End Qz1168.

Module Qz1169.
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
Import Qz115d Qze7 Qz656 Qz3b8 Qz67c Qz67e Qz1e Qz5ff Qz81 Qze1 Qz5 Qz3 Qz1 Qz682 Qz54.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz42 Qz1167 Qzd4 Qz115e Qz1168 Qz4f9 Qz5c Qz313 Qz362 Qz8c.
Lemma removal_caller_slot {F}storage(x caller:state 64 F) k:
k<>removal_row storage ->code x=guest_table ->
follows_route removal_route (removal_lookup storage)x(removal_call storage)caller ->
FLOOKUP(locals caller)k=FLOOKUP(locals x)k.
Proof.
intros Different C (p & a & D & Bind & q & b & E & Step & j & c & J & LeftStep & Id & End).
change(Some(removal_choice storage)=Some p)in D;injection D as <-.
change(Some(removal_tail storage)=Some q)in E;injection E as <-.
change(Some(removal_call storage)=Some j)in J;injection J as <-;subst c.
pose proof(removal_seq_first (removal_call storage)(removal_after storage) _ _ ltac:(intro Eq;destruct storage;discriminate Eq) LeftStep)as Same;subst b.
pose proof(removal_seq_second (removal_guard storage)(removal_tail storage) _ _ ltac:(discriminate) Step)as Run.
rewrite(framed_sound k (removal_guard storage) eq_refl _ _ _ Run Logic.I).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ x a (proj1(removal_route_checked storage)) C Bind)
as(body & ls & rt & val & u & Ent & Get & ->).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem remove_account_arguments {F}(start before caller:state 64 F)l w idx:
code start=guest_table ->reached Qz1e.entry_call start system_incorporate_call before ->
reached system_incorporate_call before(removal_call false)caller ->
extra.OPT_MMAP(eval caller)(removal_args false)=Some[ValWord l;ValWord w;ValWord idx] ->
exists ad off width,change_field off width /\w=n2w width /\eval caller(RField 1(loc "m"))=Some(ValWord ad) /\gas_cell caller ad off=Word l.
Proof.
intros C Enter Here Args.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ (proj1(removal_route_checked false))(proj2(removal_route_checked false)) C Enter Here)as(x & X & Path).
destruct(account_change_field before x (path_code _ _ C _ _ Enter) X)as(off & width & Shape & O & W).
pose proof(path_code _ _ (path_code _ _ C _ _ Enter) _ _ X)as Cx.
assert(Off:has_word caller(strlit "which")(n2w off)).
{ unfold has_word;rewrite(removal_caller_slot false x caller (strlit "which") ltac:(discriminate) Cx Path);exact O. }
assert(Width:has_word caller(strlit "esz")(n2w width)).
{ unfold has_word;rewrite(removal_caller_slot false x caller (strlit "esz") ltac:(discriminate) Cx Path);exact W. }
change(extra.OPT_MMAP(eval caller)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some[ValWord l;ValWord w;ValWord idx])in Args.
cbn [extra.OPT_MMAP]in Args;change(eval caller(loc "esz")=Some(ValWord(n2w width)))in Width;rewrite Width in Args.
destruct(eval caller(panLang.Load One _))as[v|]eqn:Read in Args;[|discriminate Args];destruct(eval caller(loc "idx"))in Args;[injection Args as -> <- _|discriminate Args].
destruct(loaded_value_address caller _ l Read)as(a & Addr & _ & Cell).
destruct(addition_inputs caller _ _ _ Addr)as(ad & delta & A & D & Eq).
change(eval caller(loc "which")=Some(ValWord(n2w off)))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
exists ad,off,width;auto 8.
Qed.
End Qz1169.

Module Qz116a.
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
Import Qz10f8.

Import Qz5ad Qz676 Qz66f Qz693 Qz675 Qz670 Qz5ae Qz18.
Import Qz2ac Qze3 Qze1 Qz10fe Qz10fb Qz10ff Qz1100 Qz10fc Qz1051 Qz17c.
Import list.
Import Qz1101 Qz150.
Local Opaque guestAst.
Import Qz680 Qz158 Qz629 Qz61c.
Import Qz682 Qz67e.
Import Qz1112 Qz1111 Qz31f Qz318 Qz31e Qz1110 Qz5ff Qz600.
Import Qz1113.
Import Qze7 Qz3b7 Qz32a Qz627.
Import Qz115d Qz115e Qz10bd.
Example vector_storage_removal_closed:forallb(excluded_entry(removal_mark true)vector_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma vector_removal_root root:List.In root vector_bodies ->
excludes_site(disallowed_parent removal_head(fun _=>false))(fun _=>true)root=true /\removal_head root=false /\
excludes_site(removal_mark true)vector_member root=true /\
List.Forall(fun p=>p=removal_call false)(collect_sites(Qz3b7.invokes_name(strlit "bal_list_remove_idx"))root).
Proof. intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;repeat constructor. Qed.
Theorem vector_remove_origin {F} root(before en:state 64 F):
List.In root vector_bodies ->code before=guest_table ->reached root before(function_body guestFn_bal_list_remove_idx)en ->
exists caller l width idx,reached root before(removal_call false)caller /\
extra.OPT_MMAP(eval caller)(removal_args false)=Some[ValWord l;ValWord width;ValWord idx] /\
has_word en(strlit "l")l /\has_word en(strlit "esz")width /\state_frame en=state_frame caller.
Proof.
intros V C At;pose proof(vector_removal_root _ V)as(Safe & Off & NoStorage & Local);destruct removal_callers_checked as(D & Parents & Sites).
destruct(reached_incoming removal_head (fun _=>false) remove_name D Parents root before en _ C Safe Off At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qz3b7.invokes_name(strlit "bal_list_remove_idx")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C Visit Mark)as Member.
assert(Caller:site=removal_call false).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Local;exact(Local site Own).
- assert(All:List.In site(guest_sites(Qz3b7.invokes_name(strlit "bal_list_remove_idx"))system_incorporate_call))by(apply in_or_app;right;exact Global).
assert(K:site=removal_call true \/site=removal_call false)by(destruct Sites as[S|S];rewrite S in All;destruct All as[<-|[<-|[]]];auto).
destruct K as[->|E];[|exact E].
pose proof(excluded_reach (removal_mark true) vector_member vector_storage_removal_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs. }
subst site;change(strlit "bal_list_remove_idx"=strlit "bal_list_remove_idx" /\removal_args false=args)in Here;destruct Here as[_ <-].
assert(Decl:FLOOKUP guest_table(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool eqn:B in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in B as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? a ? ? Ta R];subst;inversion R as[|? b ? ? Tb R2];subst;inversion R2 as[|? c ? tail Tc R3];subst;inversion R3;subst.
destruct a as[[l]| |];try discriminate Ta;destruct b as[[w]| |];try discriminate Tb;destruct c as[[i]| |];try discriminate Tc.
exists caller,l,w,i;repeat split;try assumption;reflexivity.
Qed.
End Qz116a.

Module Qz116b.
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
Import Qz115d Qze7 Qz656 Qz3b8 Qz67c Qz67e Qz1e Qz5ff Qz81 Qze1 Qz5 Qz3 Qz1 Qz682 Qz54.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz42 Qz1167 Qzd4 Qz115e Qz1168 Qz4f9 Qz5c Qz313 Qz362 Qz8c.
Import Qze3 Qz1169 Qz116a Qz10bd Qz111c Qz1104 Qz1119 Qz1090 Qz1045 Qz18 Qz378 Qz4f.
Theorem directory_removal_layout {F} root(start merge before en:state 64 F)frame:
List.In root vector_bodies ->code start=guest_table ->
reached Qz1e.entry_call start system_incorporate_call merge ->reached system_incorporate_call merge root before ->
(forall x,reached root before(removal_lookup false)x ->resident_directory_entry x frame) ->
reached root before(function_body guestFn_bal_list_remove_idx)en ->removal_list_layout en frame.
Proof.
intros V C Start Enter Directory Here.
pose proof(path_code _ _ C _ _ Start)as Cm;pose proof(path_code _ _ Cm _ _ Enter)as Cb.
destruct(vector_remove_origin root before en V Cb Here)as(caller & l & w & idx & Visit & Args & L & W & Frame).
destruct(remove_account_arguments start merge caller l w idx C Start (reached_trans _ _ _ _ _ _ Enter Visit) Args)
as(ad & off & width & Shape & -> & Read & Cell).
assert(Scope:scope_route removal_route (removal_mark false)root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(scoped_removal_lookup root false start before caller ad Scope C (reached_trans _ _ _ _ _ _ Start Enter) Visit Read)
as(x & get & ret & tab & addr & Site & T & K & At & Te & Ke & Pre & Run & Post).
destruct(Directory x Site)as(hp & accounts & key & segments & regions & H & A & Hi & Lo & Name & Key & I & Bounds & Query & Fit & Bound & Away).
change(FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord tab))in T;rewrite Name in T;injection T as <-.
destruct(builder_index_values x hp accounts 20 24 segments (fun u=>resident_account_lists u regions) I)as(Layout & Values).
assert(Rows:outer_values get accounts (resident_account_lists x regions))by(change(outer_values(state_frame get)accounts(resident_account_lists x regions));rewrite Pre;exact Values).
destruct(outer_hit_owned get ret accounts addr ad _ (path_code _ _ Cb _ _ At) Te Ke Rows Run)as(Bal & Nonce & Code).
assert(Field:resident_account_list x regions ad off width)by(destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];assumption).
change(gas_cell(state_frame caller)ad off=Word l)in Cell;rewrite Post in Cell.
destruct(resident_list_at_use x regions ad off width l hp frame Field Cell Bound Away)as(data & n & cap & Before & List).
assert(Same:state_frame en=state_frame x)by(congruence).
change(builder_list_layout(state_frame x)l data hp n cap width frame)in List;rewrite <-Same in List.
destruct List as((Data & Count & Capacity) & Nn & Positive & Nonzero & Fits & Apart).
exists l,data,n,width;split;[exact L|split;[exact W|split;[exact Data|split;[exact Count|split;[exact Nonzero|split]]]]].
- destruct Shape as[(_ & ->)|[(_ & ->)|(_ & ->)]];vm_compute;reflexivity.
- split;[pose proof(w2n_lt heap_limit);nia|].
intros a Own;destruct(Apart a Own)as(_ & Sep & Different);split;[apply Different;cbn;auto|].
unfold Qz1045.outside_bytes in Sep;destruct Sep;[left;assumption|right;nia].
Qed.
End Qz116b.

Module Qz116c.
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
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Definition indexed_vector_cells bs tx cell pins members r x:=
active_record_cells bs tx members x \/pinned_word tx cell pins x \/instance_cell r x.


Import Qz111c Qz111d Qz1160 Qz1166 Qz116b Qz115e.


Definition vector_index_names:=Eval vm_compute in call_closure 5000 [] (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition vector_index_family f:=existsb(fun k=>bool_decide(k=f))vector_index_names.
Example vector_index_closed:forallb(Qz17c.entry_ok (builder_index_name false) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz116c.

Module Qz116d.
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
Import Qzc01 Qz9d.
Import Qzdef Qz114d Qz10e4.
Import Qz114e Qz1136 Qz1104.
Import Qz1147 Qz662 Qz1030 Qz111f Qz378 Qz5ad.
Definition catalog_protected_region segments records zones b len:=
covers_list_region segments b len /\outside_catalog records zones b len.

Lemma catalog_protected_region_after_growth hp segments records zones more rs zs b len:
catalog_protected_region segments records zones b len ->
w2n b+len<=w2n hp ->directory_growth hp segments records zones more rs zs ->
catalog_protected_region more rs zs b len.
Proof.
intros ((p & n & P & L & U) & RecordApart & ListApart) End (Ext & Records & Regions);split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply RecordApart;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer & j & Old & S)|Low];[exact(ListApart peer j q cap Old S)|right;lia].
Qed.
Lemma catalog_transaction_key_segments {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones key width:
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
transaction_key_words s bs pl rows n bo arr tx log builder key width ->
forall a,query_words key width a ->exists b len,segments b len /\contained_word b len a.
Proof.
intros (old & fresh & B & Y & Group & Sep) Words a Query.
destruct(Words hp old fresh B Y Group a Query)as(r & b & len & R & Seg & Cell).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact R).
destruct(Sep r In b len Seg)as((p & cap & P & L & U) & _).
exists p,cap;split;[exact P|unfold contained_word in *;lia].
Qed.
Lemma catalog_protected_word segments records zones b len a:
catalog_protected_region segments records zones b len ->contained_word b len a ->
(exists p n,segments p n /\contained_word p n a) /\
(forall p n,catalog_regions records zones p n ->Qz1045.outside_bytes a p n).
Proof.
intros ((p & n & P & L & U) & _ & Z) Cell;split.
- exists p,n;split;[exact P|unfold contained_word in *;lia].
- intros q cap (ad & k & A & Own);destruct(Z ad k q cap A Own);
unfold contained_word in Cell;unfold Qz1045.outside_bytes;[right|left];lia.
Qed.
End Qz116d.

Module Qz116e.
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
Import Qzd5d Qzd5e Qzce0 Qz8cb Qzc06 Qz6a8.
Import alignment.
Import Qzd5c.
Import Qzd63 Qzd64.
Import Qzd5a Qzcb7.
Import Qze78 Qz10e3 Qz10e4 Qz10e8 Qz10e1 Qz10e0 Qze50 Qz107e.
Import Qz10e9 Qz110b Qz1103 Qz1104 Qz1102 Qz111d Qz670.
Import Qz111e Qz1030 Qz10cf Qz10eb Qz116c Qz662 Qz111c Qz378.
Theorem directory_from_iterator_key {F}(en:state 64 F)hp tab key segments regions frame bs pl rows n bo arr tx log builder old fresh:
resident_directory_state en hp tab segments regions ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->has_word en(strlit "addr")key ->
w2n key+20<=dimword 64 ->transaction_key_words en bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row en tx)tx_rows fresh ->
instance_group en hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
(forall r b len,List.In r fresh ->instance_segments r b len ->covers_list_region segments b len) ->
(forall x,cells frame x ->exists b len,segments b len /\contained_word b len x) ->
(forall x,cells frame x ->forall b len,regions b len ->Qz1045.outside_bytes x b len) ->
framed_directory_entry en frame.
Proof.
intros(H & Name & Base & I & Bounds & Resident) Align (Low & High) Key Fit Words Bl Tx Gr Arrays Covered Away.
exists hp,tab,key,segments,regions;split;[exact H|split;[exact Align|split;[exact High|split;[exact Low|split;[exact Name|split;[exact Key|split;[exact I|split;[exact Bounds|split]]]]]]]].
- intros x Q;destruct(Words hp old fresh Bl Tx Gr x Q)as(r & b & len & R & Seg & Cell).
destruct(Arrays r b len R Seg)as(base & size & Known & Lower & Upper);exists base,size;split;[exact Known|unfold contained_word in *;lia].
- split;[exact Fit|split;[|exact(conj Away Covered)]].
intros x Own;destruct(Covered x Own)as(b & len & R & Cell);specialize(Bounds b len R);unfold contained_word in Cell;lia.
Qed.
End Qz116e.

Module Qz116f.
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
Import Qzc01 Qz9d.
Import Qzdef Qz114d Qz10e4.
Import Qz114e Qz1136 Qz1104.
Import Qz1147 Qz662 Qz1030 Qz111f Qz5ad.
Import Qz116d Qz103a Qz103b Qz116c Qz116e Qz111c Qz111d Qz10eb Qz378 Qz10cb.
Lemma pinned_catalog_row_word {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones cell pins a:
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
w2n tx+72<=w2n hp ->pinned_transaction_rows pins ->pinned_sources s tx pins ->
pinned_word tx cell pins a ->
exists b len,catalog_protected_region segments records zones b len /\contained_word b len a.
Proof.
intros(os & fs & B & Y & Group & Sep) Tx Cell Fit Off Pins [->|[->|(offset & tab & In & [->| ->])]].
- exists cell,8;split;[exact Cell|unfold contained_word;lia].
- exists tx,72;split;[exact Tx|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- pose proof(transaction_offset_room offset(Off offset tab In))as Room.
exists tx,72;split;[exact Tx|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Off offset tab In)as Field.
apply in_map_iff in Field as(row & Offset & R).
destruct(row_binding_member s tx tx_rows fs row Y R)as(pre & item & post & Cut & Slot & _).
pose proof(proj2(proj1(Pins offset tab In)))as At.
rewrite <-Offset,(proj2 Slot)in At;injection At as <-.
assert(Member:List.In item(os++fs))by(apply in_or_app;right;rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(Seg:instance_segments item(table_address item)88)by(left;auto).
exists(table_address item),88;split;[exact(Sep item Member _ _ Seg)|].
pose proof(instance_span s hp item _ _ (proj1(proj1 Group item Member))Seg)as(_ & End).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.



Theorem catalog_vector_input_frame_for_rows {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key:
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
catalog_separates_table segments records zones r ->
aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->w2n tx+72<=w2n hp ->pinned_transaction_rows pins ->
pinned_sources s tx pins ->has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
framed_directory_entry s(sender_snapshot(indexed_vector_cells bs tx cell pins(old++fresh)r)(memory s)).
Proof.
intros Dir Snapshot Block Tx Cell Index Align Bound Fit Off Pins Addr AddrFit Key B Y Group.
pose proof Snapshot as(os & fs & O & Fs & Both & Sep).
destruct(record_groups_agree s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
set(frame:=sender_snapshot(indexed_vector_cells bs tx cell pins(os++fs)r)(memory s)).
assert(Geometry:forall a,cells frame a ->exists b len,catalog_protected_region segments records zones b len /\contained_word b len a).
{ intros a [[Bcell|[Tcell|(q & b & len & R & Seg & C)]]|[Pin|(b & len & Seg & C)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b,len;exact(conj(Sep q R b len Seg) C).
- exact(pinned_catalog_row_word s hp bs pl rows n bo arr tx log builder segments records zones cell pins a Snapshot Tx Cell Fit Off Pins Pin).
- exists b,len;exact(conj(Index b len Seg) C). }
refine(directory_from_iterator_key s hp directory key segments (catalog_regions records zones) frame bs pl rows n bo arr tx log builder os fs
(catalog_directory_resident s hp directory segments records zones Dir) Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;destruct(Geometry a A)as(b & len & P & C);exact(proj1(catalog_protected_word segments records zones b len a P C)).
- intros a A;destruct(Geometry a A)as(b & len & P & C);exact(proj2(catalog_protected_word segments records zones b len a P C)).
Qed.
End Qz116f.

Module Qz1170.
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
Theorem catalog_directory_ensure {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_bal_ensure_account)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\
(forall b len,segments b len ->more b len) /\builder_segments_agree s t segments /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base Enter (H & Name & Floor & Bounds & Index & Lists) Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp Ms Layout)as Low.
destruct(ensure_catalog_account start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia) Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_ensure_account,s)(proj1 Ms) eq_refl _ _ Run);exact Name.
Qed.
End Qz1170.

Module Qz1171.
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
Theorem catalog_after_account_binding {F}(start s t:state 64 F) q hp tab segments records zones key rv:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached Qz1e.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word caller(strlit "ad")ptr /\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\directory_growth hp segments records zones more rs zs /\catalog_directory caller stop tab more rs zs.
Proof.
intros root M Base Enter Dir Al Hi Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs & b & ls & rt & val & mid & last & Args & Look & At & Call & Post & Tail & Exit & Tick).
destruct(bound_account_scalar s t mid q (strlit "ad") vs b ls rt val rv Args Look Call Run)as(ptr & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:catalog_directory entry hp tab segments records zones)by(exact(catalog_directory_same_frame s entry hp tab segments records zones eq_refl Dir)).
destruct(catalog_directory_ensure start entry mid hp tab segments records zones key ptr M Base At D Al Hi eq_refl Query Fit Call)
as(stop & more & rs & zs & Align & Grow & Member & Ext & Kept & Progress & After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply bind_same|split]]]].
- intros x N;unfold caller;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj Grow(conj Member(conj Progress(catalog_directory_same_frame mid caller stop tab more rs zs eq_refl After))))).
Qed.
End Qz1171.

Module Qz1172.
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
Lemma catalog_remove_tail {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->has_word s(strlit "which")(n2w(account_list_offset k)) ->
has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(removal_tail false,s)=(Some(panSem.Return rv),t) ->catalog_directory t hp tab segments records zones.
Proof.
intros M Dir A Read Off Width Id Run.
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
pose proof(catalog_directory_remove entry fin hp tab segments records zones ad k l v
(catalog_directory_same_frame s entry hp tab segments records zones eq_refl Dir) A Cell M eq_refl eq_refl Call)as Final.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn [evaluate_body eval]in End;injection End as _ <-.
exact(catalog_directory_same_frame fin (empty_locals u) hp tab segments records zones Frame Final).
Qed.
End Qz1172.

Module Qz1173.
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
Theorem catalog_remove_function {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->has_word s(strlit "addr")key ->
has_word s(strlit "which")(n2w(account_list_offset k)) ->has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->catalog_directory t hp tab segments records zones.
Proof.
intros M Dir Key Off Width Id Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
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
apply(catalog_directory_same_frame s t hp tab segments records zones);[rewrite Exit;exact Fr|exact Dir].
- destruct(scalar_load_word _ _ _ LoadedValue)as(ad & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(removal_tail false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(builder_index_values s hp tab 20 24 segments(fun _ p=>records p) Index)as(Layout & Values).
pose proof(outer_hit_owned get z tab key ad records (proj1 M) eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
apply(catalog_directory_same_frame last t hp tab segments records zones Exit).
refine(catalog_remove_tail entry last hp tab segments records zones k ad idx rv (path_mapped _ _ _ _ M At)
(catalog_directory_same_frame s entry hp tab segments records zones Fr Dir) A _ _ _ _ Tail).
+ cbn [eval loc];rewrite Row;reflexivity.
+ unfold has_word;rewrite Local by discriminate;exact Off.
+ unfold has_word;rewrite Local by discriminate;exact Width.
+ unfold has_word;rewrite Local by discriminate;exact Id.
Qed.
End Qz1173.

Module Qz1174.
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
Theorem catalog_account_row_function {F}kind k(start s t:state 64 F) hp tab segments records zones key idx rv:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body(row_function kind))s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->row_values kind s ->evaluate(function_body(row_function kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros Pair M Base At Dir Al High Key Query Fit I V Run.
assert(Body:function_body(row_function kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](row_update kind))by(destruct Pair as[(-> & _)|(-> & _)];reflexivity).
rewrite Body in At,Run.
destruct(catalog_after_account_binding start s t (row_update kind) hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l & Arg & Cell).
assert(Id:has_word caller(strlit "idx")idx)by(unfold has_word;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> & _)|(-> & _)].
- destruct V as(w & Val & Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c & len & C & L);exists c,len;unfold has_word;rewrite !Locals by discriminate;auto. }
destruct(catalog_directory_row kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow) Arg Id Values Tail)as(stop & more & fresh & Room & Second & End).
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]];exact(catalog_directory_same_frame last t stop tab more rs fresh Exit End).
Qed.
End Qz1174.

Module Qz1175.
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
Theorem catalog_nonce_function {F}(start s t:state 64 F) hp tab segments records zones key idx val rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_add_nonce_change)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base At Dir Al High Key Query Fit I V Run.
destruct(catalog_after_account_binding start s t _ hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & Read & Rest & ->);destruct(scalar_load_word _ _ _ Read)as(l & ->).
destruct(local_field_pointer caller _ _ l Read)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in * end.
assert(Same:state_frame scan=state_frame caller)by reflexivity.
assert(D:catalog_directory scan mid tab seg rs zs)by(exact(catalog_directory_same_frame caller scan mid tab seg rs zs Same Next)).
assert(Id:has_word scan(strlit "idx")idx /\has_word scan(strlit "new_nonce")val).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(catalog_directory_nonce scan u mid tab seg rs zs ptr l idx val rv D Member Cell (path_mapped _ _ _ _ M Here)(proj2 Grow)(bind_same _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop & more & fresh & Room & Second & End).
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]].
apply(catalog_directory_same_frame u t stop tab more rs fresh);[rewrite Exit;reflexivity|exact End].
Qed.
End Qz1175.

Module Qz1176.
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
Import Qze7 Qz5 Qz3 Qz81 Qze1 Qz1 Qz3b7 Qz32a Qz31f Qz318 Qz31e Qz5ff.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Import Qz10bd Qz1168 Qz1110 Qz1113.
Definition vector_tag (p:prog 64):N:=match p with
|DecCall _ One f _ (DecCall _ One g [panLang.Load _ _;Const w;_] _)=>
if bool_decide(f=strlit "bal_ensure_account" /\g=strlit "lst_upsert_idx") then
if bool_decide(w=n2w 40) then 1 else if bool_decide(w=n2w 24) then 2 else 0 else 0
|DecCall _ One f _ (Dec n _ (panLang.Load _ _) (Dec _ _ _ (Dec _ _ _ _)))=>
if bool_decide(f=strlit "bal_ensure_account" /\n=strlit "l") then 3 else 0
|_=>if account_change_head p then 4 else 0 end.
Definition exact_vector_head(body p:prog 64):=negb(vector_tag p=?0) &&(vector_tag p=?vector_tag body).
Definition vector_origin_ok (name:funname)(body:prog 64):=
forallb(declaration_origin(exact_vector_head body)(fun f=>bool_decide(f=name)))(functions guestAst) &&
forallb(excluded_entry(disallowed_parent(exact_vector_head body)(fun _=>false))(fun _=>true))(functions guestAst) &&
excludes_site(disallowed_parent(exact_vector_head body)(fun _=>false))(fun _=>true)system_incorporate_call &&
negb(exact_vector_head body system_incorporate_call) && exact_vector_head body body.
Example vector_origin_checks:
vector_origin_ok(strlit "add_balance_change")(function_body guestFn_add_balance_change)=true /\
vector_origin_ok(strlit "add_nonce_change")(function_body guestFn_add_nonce_change)=true /\
vector_origin_ok(strlit "add_code_change")(function_body guestFn_add_code_change)=true /\
vector_origin_ok(strlit "bal_remove_change")(function_body guestFn_bal_remove_change)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma vector_entry_parameters {F}name body(before en:state 64 F):
vector_origin_ok name body=true ->code before=guest_table ->reached system_incorporate_call before body en ->
exists vs ls rt,lookup_code guest_table name vs=Some(body,(ls,rt)) /\locals en=ls.
Proof.
intros Check C At;unfold vector_origin_ok in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((D & Parents) & Safe) & Off) & Yes);apply negb_true_iff in Off.
destruct(reached_incoming (exact_vector_head body)(fun _=>false)(fun f=>bool_decide(f=name)) D Parents system_incorporate_call before en body C Safe Off At Yes)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;exists vals,ls,rt;rewrite(path_code _ _ C _ _ Visit)in Look;auto.
Qed.
End Qz1176.

Module Qz1177.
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
Import Qze7 Qz5 Qz3 Qz81 Qze1 Qz1 Qz3b7 Qz32a Qz31f Qz318 Qz31e Qz5ff.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz10bd Qz1168 Qz1110 Qz1113.
Import Qz1176 Qzef.
Import list.
Ltac vector_lookup_types Look Locals Decl :=
revert Locals;unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look];
apply Bool.andb_true_iff in OK as[_ Rel];apply bool_decide_spec in Rel;
repeat match type of Rel with list.LIST_REL _ (_::_) _=>inversion Rel;subst;clear Rel;match goal with H:list.LIST_REL _ _ _|-_=>rename H into Rel end end;
inversion Rel;subst;clear Rel;injection Look as <-;let Loc := fresh in intro Loc;unfold has_word;rewrite Loc;
cbn [snd] in *;repeat match goal with H:One=shape_of ?x |- _=>destruct(shaped_one x(eq_sym H))as[? ->];clear H end.
Lemma vector_balance_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_add_balance_change)en ->exists key idx,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx /\row_values BalanceRow en.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj1 vector_origin_checks) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(function_body guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma vector_nonce_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_add_nonce_change)en ->exists key idx val,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx /\has_word en(strlit "new_nonce")val.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj1(proj2 vector_origin_checks)) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(function_body guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma vector_code_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_add_code_change)en ->exists key idx,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx /\row_values CodeRow en.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj1(proj2(proj2 vector_origin_checks))) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma vector_remove_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_bal_remove_change)en ->exists key idx,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj2(proj2(proj2 vector_origin_checks))) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
End Qz1177.

Module Qz1178.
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
Theorem catalog_vector_function {F}(start before s t:state 64 F) cmd hp tab segments records zones rv:
List.In cmd vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call before ->
reached system_incorporate_call before cmd s ->catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall key,has_word s(strlit "addr")key ->(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros Choices M Base Start At Dir Al High Query Run.
pose proof(path_code _ _ (proj1 M) _ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(catalog_account_row_function BalanceRow BalanceList start s t hp tab segments records zones key idx rv (or_introl(conj eq_refl eq_refl)) M Base Enter Dir Al High K Q Fit I V Run).
- destruct(vector_nonce_parameters before s C At)as(key & idx & v & K & I & V);destruct(Query key K)as(Q & Fit).
exact(catalog_nonce_function start s t hp tab segments records zones key idx v rv M Base Enter Dir Al High K Q Fit I V Run).
- destruct(vector_code_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(catalog_account_row_function CodeRow CodeList start s t hp tab segments records zones key idx rv (or_intror(conj eq_refl eq_refl)) M Base Enter Dir Al High K Q Fit I V Run).
- destruct(vector_remove_parameters before s C At)as(key & idx & K & I).
destruct(account_change_field before s C At)as(off & width & Shape & O & W).
exists hp,segments,records,zones;split;[lia|split;[apply directory_growth_refl|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(catalog_remove_function s t hp tab segments records zones BalanceList key idx rv)|apply(catalog_remove_function s t hp tab segments records zones NonceList key idx rv)|apply(catalog_remove_function s t hp tab segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qz1178.

Module Qz1179.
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
Import Qz5ff Qz10bc Qz10e9 Qz10eb Qz10e4 Qze9a Qz107e Qz103b Qz8b7.
Import Qz116c Qz1157 Qz116f Qz116d Qz1178 Qz1156 Qz114e Qz1136 Qz111f Qz114d Qz1177 Qz1160 Qz1166 Qz116b Qz115e Qz111c Qz111d Qz1030.
Import Qz114c.
Theorem catalog_indexed_vector_transfer_for_rows {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
separated_builder_index u bs pl rows n bo arr tx log builder buf segments records zones ->pinned_sources u tx pins ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
exists stop more rs zs,w2n hp<=w2n stop /\directory_growth hp segments records zones more rs zs /\
catalog_directory z stop directory more rs zs /\catalog_table_snapshot z stop bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables z bs pl rows n bo arr tx log builder /\
separated_builder_index z bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory z a=memory u a) /\retains_account_write u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz10bc.withdrawal_account_changes)by(cbn[Qz10bc.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks [] cmd=true /\writes_other_heap cmd=true /\excludes_site mem_init_mark after_memory_init cmd=true /\
keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ts")preserves_transaction_pointer cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first [lookup_merge_table_body Look (function_body guestFn_add_balance_change)
|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)
|lookup_merge_table_body Look (function_body guestFn_add_code_change)
|lookup_merge_table_body Look (function_body guestFn_add_storage_write)
|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)
|lookup_merge_table_body Look (function_body guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Tx).
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-;pose proof(proj1 Dir)as H.
destruct(returning_marked_heap_floor cmd u z (w2n hp) rv C Marks Pure NoInit
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range u).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(cmd,u)
(reached_trans _ _ _ _ _ _ ToB At) Pure _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(frame:=sender_snapshot(indexed_vector_cells bs tx cell pins(old++fresh)r)(memory u)).
assert(SafeWord:owned_below frame hp).
{ intros a [Inside|[Pinned|(q & len & Seg & Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer & base & len & R & Seg & _ & Bound)]];try lia.
pose proof(instance_span u hp peer base len (proj1(proj1 Gr peer R))Seg);lia.
- apply(proj2(pinned_heap_interval_for_rows u bs pl rows n bo arr tx log builder hp cell pins Group H ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia) Before ltac:(lia) Off (fun off tab I=>proj2(proj1(Pin off tab I))) a Pinned)).
- pose proof(instance_span u hp r q len Ready Seg);unfold contained_word in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
assert(Bound:96<=w2n hp<=w2n heap_limit)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
pose proof(catalog_vector_input_frame_for_rows u hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key
Dir Snapshot BlockOwned TxOwned CellOwned SeparatedRanges A Bound TL Off Pin K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here). }
assert(Words:forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a)by(intros;apply Keep;left;assumption).
destruct(catalog_vector_function start en u z cmd hp directory segments records zones rv Vbody M Base Root
(reached_trans _ _ _ _ _ _ Bsite At) Dir A Hi
ltac:(intros key K;destruct(Operand key K)as(Fit & Q);split;[exact(catalog_transaction_key_segments u hp bs pl rows n bo arr tx log builder segments records zones key 20 Snapshot Q)|exact Fit]) Run)
as(top & more & rs & zs & Large & Progress & Final).
pose proof(proj1 Final)as PFinal;unfold heap_ptr_at in Ptr,PFinal;rewrite Ptr in PFinal;injection PFinal as <-.
assert(Kept:catalog_table_snapshot z stop bs pl rows n bo arr tx log builder more rs zs /\retains_account_write u z bs pl rows n bo arr tx log builder).
{ refine(catalog_snapshot_after_growth u z hp stop bs pl rows n bo arr tx log builder segments records zones more rs zs Snapshot Progress
(proj1 Grow) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _).
- split;[exact Dom|intros a Own;apply Words;left;exact Own].
- split;[exact Dom|intros a Own;apply Words;right;left;exact Own].
- intros xs ys X Y All peer base len a Inside Seg Own.
destruct(record_groups_agree u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Words;right;right;exists peer,base,len;auto. }
exists stop,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Progress|split;[exact Final|split;[exact(proj1 Kept)|]]]].
split.
- refine(active_sparse_frame u z bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(cmd,u) C Block _ _ Run).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(cmd,u) C Tx _ _ Run).
+ intros xs ys X Y All;destruct(record_groups_agree u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-);exact Words.
- split;[|split;[intros a Own;apply Keep;right;left;exact Own|exact(proj2 Kept)]].
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists u z bs tx hp stop _ old fresh xs ys ltac:(lia) TL (proj1 Grow) B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exists r;split.
+ assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
rewrite(run_keeps_key _ _ vector_index_closed (cmd,u) C Key _ _ Run);exact Name.
+ split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|]]]]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame u z hp stop _ _ _ (table_lanes r) _ Content (proj1 Grow) W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;right;exists base,len;auto.
* exact(catalog_table_after_growth u hp r segments records zones more rs zs Ready SeparatedRanges Progress).
Qed.

Theorem catalog_indexed_vector_transfer {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
separated_builder_index u bs pl rows n bo arr tx log builder buf segments records zones ->pinned_sources u tx pins ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
exists stop more rs zs,w2n hp<=w2n stop /\directory_growth hp segments records zones more rs zs /\
catalog_directory z stop directory more rs zs /\catalog_table_snapshot z stop bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables z bs pl rows n bo arr tx log builder /\
separated_builder_index z bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory z a=memory u a) /\retains_account_write u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M B Root Low Before Off.
exact(catalog_indexed_vector_transfer_for_rows start en b u z bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f vs cmd ls rt rv M B Root Low Before (withdrawal_pinned_transaction_rows pins Off)).
Qed.
End Qz1179.

Module Qz117a.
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
Import Qz1080 Qz1081 Qz107b Qz682 Qze0.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition pending_builder_index p:=forall s t rv,reached index_body start p s ->has_word s(strlit "kb")buf ->
P(state_frame s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(state_frame t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,index_key_piece p ->reached index_body start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t).
Hypothesis Miss:pending_builder_index(builder_read_bind storage).
Lemma builder_index_prefix_key p q:index_key_piece p ->falls_through p=true ->pending_builder_index q ->pending_builder_index(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(returning_sequence _ _ _ _ _ Fall Run)as(mid & Put & Tail).
destruct(Key p s mid Piece (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) K Put Live)as(L & G).
apply(Next mid t rv (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold has_word;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma builder_index_prefix_lookup retshape args g e:
pending_builder_index(DecCall(strlit "m")retshape(strlit "htab_get")args (Seq(If g(panLang.Return e)Skip)(builder_read_bind storage))).
Proof.
intros s t rv At K Live Run;destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(path_code _ _ (proj1 M) _ _ At)in Look;lookup_merge_table_body Look (function_body guestFn_htab_get).
pose proof(get_return_frame _ mid val (path_code _ _ (proj1 M) _ _ Enter) Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by(exact Frame);rewrite Exit.
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit & Body)].
- now rewrite H,Fr.
- apply(Miss pre last rv Visit);[unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem builder_index_from_miss {F}storage(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):
mapped start ->
(forall p s t,index_key_piece p ->reached(builder_index_body storage)start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t)) ->
pending_builder_index storage start buf P (builder_read_bind storage) ->
forall t rv,FLOOKUP(globals start)builder_key=Some(ValWord buf) ->
P(state_frame start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->P(state_frame t).
Proof.
intros M Key Miss t rv B Live Run.
assert(At:reached (builder_index_body storage) start (builder_index_body storage) start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
all:rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
all:change(FLOOKUP(globals start)builder_key=Some x)in Read;rewrite B in Read;injection Read as <-.
all:rewrite Final;change(P(state_frame last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with pending_builder_index ?mode _ _ _ _=>
assert(Prefix:pending_builder_index mode start buf P q);
[|exact(Prefix en last rv Visit (bind_same _ _ _) Live Tail)]end end.
all:repeat first[solve[eapply builder_index_prefix_lookup;[exact M|exact Miss]]|
eapply builder_index_prefix_key;[exact Key|unfold index_key_piece;auto 6|reflexivity|]].
Qed.

Theorem account_index_from_miss {F}(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):
mapped start ->
(forall p s t,index_key_piece p ->reached(builder_index_body false)start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t)) ->
pending_builder_index false start buf P (builder_read_bind false) ->
forall t rv,FLOOKUP(globals start)builder_key=Some(ValWord buf) ->
P(state_frame start) ->evaluate(builder_index_body false,start)=(Some(panSem.Return rv),t) ->P(state_frame t).
Proof. exact(builder_index_from_miss false start buf P). Qed.
End Qz117a.

Module Qz117b.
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
Import Qz102e Qz1049 ProtectedGlobal Qz74 Qz10c7 Qz103a Qz378.
Lemma builder_index_key_piece_for_rows {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log builder cell pins:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->
pinned_transaction_rows pins ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
pinned_sources s tx pins ->evaluate(p,s)=(None,t) ->
locals t=locals s /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a).
Proof.
intros Piece M K Low Lo Hi Prior Off G Pins Run.
pose proof G as(hp & xs & ys & H & A & Max & BL & TL & _).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact Loc|split].
- refine(active_sparse_frame s t bs pl rows n bo arr tx log builder hp hp G H _ A ltac:(lia) (Same _) (Same _) Dom Byte _).
+ unfold heap_ptr_at;rewrite Same;exact H.
+ intros old fresh B T Gr a [Bound|[Bound|(r & base & len & R & Seg & Cell)]];apply Around.
* unfold contained_word in Bound;lia.
* unfold contained_word in Bound;lia.
* destruct(proj1 Gr r R)as(_ & Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
unfold segment_apart in Away;unfold contained_word in Cell;lia.
- assert(Scratch:exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len)
by(exists base0,size0;split;[exact Region|lia]).
intros a Owned;apply Around;exact(proj2(pinned_scratch_geometry_for_rows s bs pl rows n bo arr tx log builder buf hp cell pins G H Scratch Hi ltac:(lia)
Off (fun off tab I=>proj2(proj1(Pins off tab I))) a Owned)).
Qed.
End Qz117b.

Module Qz117c.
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
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import SourceSemantics.
Import Qz103c Qzde2 Qz103b Qz1054 Qzcdb Qz8d7 Qzcee Qzd14 Qz5d5 Qz44f Qz8e9 Qz23 Qz8b8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz450 Qz10cd Qz10ce Qz10cf Qz1051 Qz1052 Qz107b Qz8d7.
Import Qz117a Qz117b Qz10e9 Qz10e8 Qz10e5 Qzc08 Qz8b7.
Import alignment.
Import Parameters.
Definition index_item_inputs {F}(en:state 64 F)bs pl rows n bo arr tx log builder:=
(forall u,reached index_body en(builder_read_bind false)u ->exists item finish aw i addr value,
has_word u(strlit "addr")addr /\prior_transaction_item item u bs pl rows n bo arr tx log builder aw /\
has_word item(strlit "t")aw /\has_word item(strlit "ordinal")i /\
evaluate(function_body guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish)).
End Qz117c.

Module Qz117d.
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
Import Qz1156 Qz1145 Qz1147 Qz114e Qz111f Qz1136 Qz1104 Qzdef.
Import Qz114c.
Lemma catalog_builder_key_piece {F}(s t:state 64 F)p hp directory segments records zones buf bs pl rows n bo arr tx log:
let builder:=BuilderKeyBuffer buf in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
covers_list_region segments buf 64 ->outside_catalog records zones buf 64 ->
evaluate(p,s)=(None,t) ->
catalog_directory t hp directory segments records zones /\
catalog_table_snapshot t hp bs pl rows n bo arr tx log builder segments records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros builder Piece M Key Low High TxFit Dir Snap Covered (RecordsAway & ListsAway) Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) Key ltac:(pose proof(w2n_lt hp);lia) Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Same;exact(proj1 Dir)).
destruct(catalog_external_write s t hp hp directory segments segments records zones (fun b len=>b=buf /\len=64)
Dir M Dom Byte Ptr (N.le_refl _) (or_introl eq_refl) (Same _) ltac:(intros a Bound Out;apply Around;exact(Out buf 64(conj eq_refl eq_refl)))
ltac:(intros b len (-> & ->);exact Covered) ltac:(intros ad b len R (-> & ->);exact(RecordsAway ad R))
ltac:(intros ad k b len z cap A Z (-> & ->);exact(ListsAway ad k b len A Z)))as(Final & Grow).
split;[exact Final|].
refine(catalog_snapshot_after_growth s t hp hp bs pl rows n bo arr tx log builder segments records zones segments records zones Snap Grow (N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _).
- split;[exact Dom|intros a Bound;unfold contained_word in Bound;apply Around;lia].
- split;[exact Dom|intros a Bound;unfold contained_word in Bound;apply Around;lia].
- intros old fresh B Y Gr r b len a In Seg Bound.
assert(Reservation:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx buf 64).
{ left;unfold withdrawal_block_regions,builder;cbn[builder_base builder_end].
right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(proj2(proj1 Gr r In)buf 64 b len Reservation Seg)as Away.
unfold segment_apart in Away;unfold contained_word in Bound;apply Around;lia.
Qed.
End Qz117d.

Module Qz117e.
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
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1030 Qzde4 Qz8d5 Qz103a.
Import Qz10f0 Qz10e9 Qz10e4.
Import Qz1150 Qz114e Qz111f Qz1136 Qz1144 Qz1157 Qz1159 Qz115a.
Import Qz114c.
Theorem catalog_block_read_mark {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder addr ret keybuf:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_directory s hp directory segments records zones ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros M G Dir Index Snapshot Addr Fit Query Run.
pose proof G as(front & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-.
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(De:catalog_directory en hp directory segments records zones)
by(exact(catalog_directory_same_frame s en hp directory segments records zones Entry Dir)).
assert(Snap:catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones)
by(change(catalog_table_snapshot(state_frame en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot).
destruct(Snap)as(os & fs & B & Y & Group & Sep).
assert(Cover:forall h xs ys,List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row en tx)tx_rows ys ->instance_group en h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall x,query_words addr (record_key_size row)x ->exists b len,
(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\table_address q<>table_address item /\instance_segments q b len) /\contained_word b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q & b & len & InQ & Seg & Cell).
assert(Gr0:instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh))
by(change(instance_group(state_frame en)hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old)
by(change(List.Forall2(represents_block_row(state_frame en)bs)(block_rows++[account_index_table]) old);rewrite Entry;exact Block).
assert(T0:List.Forall2(represents_block_row en tx)tx_rows fresh)
by(change(List.Forall2(represents_block_row(state_frame en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(record_groups_agree en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique).
apply in_or_app;right;rewrite <-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
destruct(catalog_record_set_snapshot en fin hp directory segments records zones bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv De Ge Member Se Me T K V Fit Cover
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep) Body)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(catalog_directory_same_frame fin t top directory more records zones Exit Final)|split]]].
- change(catalog_table_snapshot(state_frame t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- split.
2:{ intros r Present;change(account_write_member(state_frame t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
- change(account_write_member(state_frame en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
- assert(InR:List.In r fresh)by(exact(account_write_member_in_group s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)).
intro E;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique).
apply in_or_app;right;rewrite <-E;apply in_map;apply in_or_app;right;exact InR. }
refine(separated_builder_index_same_frame fin t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(catalog_index_peer_set en fin bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv keybuf segments more records zones
Ge Member Se Me T K V Fit Cover _ (proj1 Progress) Body).
exact(separated_builder_index_same_frame s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index).
Qed.
End Qz117e.

Module Qz117f.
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
Import Qz1156 Qz114e Qz111f Qz1136 Qz114b Qz114a Qz8b7.
Example witness_accounts_key:
forallb(Qz17c.entry_ok(strlit "bal_accounts")ws_member)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz114c.
Theorem catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
catalog_directory en hp directory segments records zones ->
catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones ->
(forall b len,directory_read_piece en hp directory segments records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists top,w2n hp<=w2n top /\catalog_directory last top directory segments records zones /\
catalog_table_snapshot last top bs pl rows n bo arr tx log builder segments records zones /\retains_account_write en last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Dir Snap Geo Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj1 Me)as C.
pose proof G as(h & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in Hp;rewrite (proj1 Dir) in Hp;injection Hp as <-.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)Hi)))Run)as(top & Ptr & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[lia|split].
- refine(catalog_directory_piece_frame en last hp top directory segments segments records zones Dir Me Dom Byte Ptr (proj1 Grow) (or_introl eq_refl)
(run_keeps_key _ _ (proj1 witness_accounts_key)(after_block_read,en) C (proj2 witness_accounts_key) _ _ Run) _).
intros b len Piece a Cell;destruct(Geo b len Piece)as(NibFit & Old).
pose proof(directory_piece_bounds en hp directory segments records zones Dir b len Piece)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
- refine(catalog_snapshot_after_growth en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Grow) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _).
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
+ intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold contained_word in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
Qed.
End Qz117f.
