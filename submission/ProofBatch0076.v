From Candidate Require Import ProofBatch0073 ProofBatch0069 ProofBatch0068 ProofBatch0055 ProofBatch0053 ProofBatch0046 ProofBatch0033 ProofBatch0001 ProofBatch0039 ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0013 ProofBatch0011 ProofBatch0051 ProofBatch0067 ProofBatch0040 ProofBatch0044 ProofBatch0002 ProofBatch0006 ProofBatch0023 ProofBatch0028 ProofBatch0074 ProofBatch0075 ProofBatch0059 ProofBatch0021 ProofBatch0018 ProofBatch0038 ProofBatch0066 ProofBatch0054 ProofBatch0024 ProofBatch0050 ProofBatch0029 ProofBatch0037 ProofBatch0072 ProofBatch0060 ProofBatch0022 ProofBatch0026 ProofBatch0049 ProofBatch0048 ProofBatch0010 ProofBatch0014 ProofBatch0052 ProofBatch0045 ProofBatch0057 ProofBatch0005 ProofBatch0032 ProofBatch0058 ProofBatch0043 ProofBatch0035 ProofBatch0036 ProofBatch0034 ProofBatch0025 ProofBatch0020 ProofBatch0065 ProofBatch0064 ProofBatch0041 ProofBatch0047 ProofBatch0004 ProofBatch0042 ProofBatch0056 ProofBatch0007 ProofBatch0063 ProofBatch0061 ProofBatch0062 ProofBatch0070 ProofBatch0071 ProofBatch0009 ProofBatch0008 ProofBatch0027 ProofBatch0030 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1880.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187d Qz187c Qz1863 Qz149d Qz1866 Qz993 Qz1860 Qz187e Qzae9 Qz186d Qz157 Qz1c8.
Import Qz681 Qz6af Qz6b0.
Definition sender_read_before_edit {F}(s:state 64 F)tx key:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab overlay stop ks ns,leaf_table_slot s tx 8 tab /\leaf_table_slot s tx 16 overlay /\
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key /\
memory s(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1) /\
w2n overlay+88<=w2n stop /\w2n stop<=w2n key /\empty_owned_table s stop overlay 20 24 no_segments.
Theorem first_mark_before_edit {F}(s t:state 64 F)tx key h:
mapped s ->has_word s(strlit "addr")key ->aligned 3 key ->w2n key+20<=dimword 64 ->w2n h<=w2n key ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->sender_empty_rows s tx h ->
evaluate(sender_record_read,s)=(None,t) ->sender_read_before_edit t tx key.
Proof.
intros M Addr Al Fit Low Ts (boundary & Top & Tables) Run.
destruct(Tables 8(or_introl eq_refl))as(tab & endr & [Dr Sr] & Rlo & Rcap & Rend & MidR & R).
destruct(Tables 16(or_intror(or_introl eq_refl)))as(overlay & endo & [Do So] & Olo & Ocap & Oend & MidO & O).
change(w2n endr<=w2n boundary)in MidR;change(w2n boundary<=w2n overlay)in MidO.
destruct(first_sender_mark_frame s t tx tab endr key _ M Ts (conj Dr Sr) R ltac:(lia) Al Fit Addr Run)
as(ks & ns & View & Lane & G & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[rewrite G;exact Ts|exists tab,overlay,endo,ks,ns].
assert(Hdr:forall off,off<=64 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Bound;unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split;[split;[rewrite D;exact Dr|rewrite Hdr by lia;exact Sr]|].
split;[split;[rewrite D;exact Do|rewrite Hdr by lia;exact So]|].
split;[exact View|split;[exact Lane|split;[exact Ocap|split;[lia|]]]].
apply(empty_header_transport s t endo endo overlay 20 24 no_segments O (N.le_refl _) D).
intros j J;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(pose proof(w2n_lt endo);lia);lia.
Qed.
End Qz1880.

Module Qz1881.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187d Qz187c Qz1863 Qz149d Qz1866 Qz993 Qz1860 Qz187e Qzae9 Qz186d Qz157 Qz1c8.
Import Qz681 Qz6af Qz6b0.
Import Qz187f Qz1880 Qzde5 Qzcfa.
Definition sender_read_cells tx key tab ks ns overlay (a:word 64):=
a=(tx+n2w 8)%w \/a=(tx+n2w 16)%w \/singleton_sender_cells tab ks(n2w 24)ns(n2w 1)key a \/
a=node_field_word ns(n2w 1)(n2w 8) \/exists j,j<=80 /\a=(overlay+n2w j)%w.
Lemma sender_read_carry {F}(s t:state 64 F)tx key:
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall tab ks ns overlay,leaf_table_slot s tx 8 tab ->leaf_table_slot s tx 16 overlay ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
forall a,sender_read_cells tx key tab ks ns overlay a ->memory t a=memory s a) ->
sender_read_before_edit s tx key ->sender_read_before_edit t tx key.
Proof.
intros G D E Keep (Ts & tab & overlay & stop & ks & ns & R & O & View & Lane & End & Low & Empty).
specialize(Keep tab ks ns overlay R O View).
split;[rewrite G;exact Ts|exists tab,overlay,stop,ks,ns].
destruct R as[Dr Sr];destruct O as[Do So].
split;[split;[rewrite D;exact Dr|unfold gas_cell;rewrite Keep by(left;reflexivity);exact Sr]|].
split;[split;[rewrite D;exact Do|unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact So]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros a C;apply Keep;right;right;left;exact C|exact View]|].
split;[rewrite Keep by(right;right;right;left;reflexivity);exact Lane|split;[exact End|split;[exact Low|]]].
apply(empty_header_transport s t stop stop overlay 20 24 no_segments Empty (N.le_refl _) D).
intros j J;unfold gas_cell;apply Keep;right;right;right;right;exists j;auto.
Qed.
Lemma sender_read_repeat {F}(s t:state 64 F)tx key:
mapped s ->has_word s(strlit "addr")key ->sender_read_before_edit s tx key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->sender_read_before_edit t tx key.
Proof.
intros M A S Run;pose proof S as(Ts & tab & overlay & stop & ks & ns & R & _ & V & Lane & _).
destruct(repeated_sender_mark s t tx tab ks ns key M Ts R V Lane A Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
apply(sender_read_carry s t tx key ltac:(rewrite G;reflexivity) D E);[intros;apply W|exact S].
Qed.
End Qz1881.

Module Qz1882.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.

Import Qz1736 Qz1881 Qz1880 Qz149d Qz157 Qz67f Qz956 Qz553.
Import lemmas.
Import Qz183 Qz63 Qz157 Qz46 Qz186 Qzf76 Qz680 Qzdeb Qz39b Qz598 Qz17c Qz15a.
Lemma resident_read_owned {F}(s:state 64 F)h item ks ns key x:
instance_ready s h item ->table_bytes item=20 ->table_stride item=24 ->
singleton_sender_view s (table_address item)ks(n2w 24)ns(n2w 1)key ->
singleton_sender_cells(table_address item)ks(n2w 24)ns(n2w 1)key x \/x=node_field_word ns(n2w 1)(n2w 8) ->
instance_cell item x \/query_words key 20 x.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape) Size Str V Cell.
set(a:=table_arrays_at item)in *;set(cap:=array_capacity a)in *.
assert(Ix:1<=cap)by(unfold cap,array_capacity;lia).
assert(L:exists pos,insertion_table_layout s (table_address item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (Lo & Room & Lim) & KL & KN & _ & _ & _ & _ & [_ K] & [_ N] & _).
destruct V as(_ & _ & [_ K'] & [_ N'] & _);rewrite K in K';injection K' as <-;rewrite N in N';injection N' as <-.
assert(Node:forall j,j<=24 ->instance_cell item(node_field_word(array_nodes a)(n2w 1)(n2w j))).
{ intros j J;exists(array_nodes a),((cap+1)*32);split;[right;right;left;auto|].
assert(W:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold contained_word;rewrite(bounded_node_field (array_nodes a) (n2w 1) (n2w j) cap ltac:(pose proof(w2n_lt(array_order a));lia) ltac:(exact Ix) ltac:(rewrite W;lia)),W.
change(w2n(n2w 1:word 64))with 1;lia. }
destruct Cell as[[(off & Off & ->)|[->|(j & J & [->| ->])]]| ->].
- left;exists(table_address item),88;split;[left;auto|].
assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes a));lia);lia.
- left;apply Node;lia.
- left;exists(array_keys a),((cap+1)*24);split;[right;left;split;[reflexivity|rewrite Str;reflexivity]|].
destruct(row_query_segment(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia) Ix
ltac:(pose proof(w2n_lt(array_nodes a));lia))as(_ & Words).
apply Words;exists j;split;[exact J|unfold sender_leaf_key;rewrite(proj1 WORD_ADD_0);reflexivity].
- right;exists j;auto.
- left;apply Node;lia.
Qed.
Section Peers.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Definition transaction_peer_cell (s:state 64 F) x:=forall hp old fresh,
heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp regular(old++fresh) ->
exists b len,((b=tx /\len=72) \/extra b len \/exists q,List.In q fresh /\table_bytes q=20 /\instance_segments q b len) /\contained_word b len x.
Theorem sender_block_set_keeps (s t:state 64 F) tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
gas_cell s bs(record_offset account_index_table)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall x,transaction_peer_cell s x ->memory t x=memory s x.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Slot M T K V (Fit & Covered) Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b & len & Own & Word).
destruct(row_binding_member s bs _ old account_index_table Block ltac:(apply in_or_app;right;left;reflexivity))
as(pre & item & post & -> & ([D Field] & Size & Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Lst:(pre++item::post)++fresh=pre++item::(post++fresh))by(rewrite <-app_assoc;reflexivity).
rewrite Lst in Unique,Full.
destruct(set_group_member s t hp combined pre item (post++fresh) key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c & n & E & C);exists c,n;split;[left;right;exact E|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M ltac:(rewrite <-Addr;exact T) K V Run)as(_ & _ & _ & _ & _ & _ & Keep).
apply(Keep b len x);[|exact Word].
destruct Own as[R|[E|(q & Q & _ & Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
apply in_or_app;right;apply in_or_app;right;exact Q.
Qed.
Lemma sender_cells_peer (s:state 64 F) key tab ks ns overlay:
w2n tx+72<dimword 64 ->query_owned extra key ->
leaf_table_slot s tx 8 tab ->leaf_table_slot s tx 16 overlay ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
forall x,sender_read_cells tx key tab ks ns overlay x ->transaction_peer_cell s x.
Proof.
intros Fit [_ Query] [_ Read] [_ Over] View x Cell hp old fresh H Block Tx Group.
assert(Record:forall j,j<=64 ->exists b len,
((b=tx /\len=72) \/extra b len \/exists q,In q fresh /\table_bytes q=20 /\instance_segments q b len) /\
contained_word b len (tx+n2w j)%w).
{ intros j J;exists tx,72;split;[left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct Cell as[->|[->|[C|[C|C]]]];[apply Record;lia|apply Record;lia| | |].
1,2: destruct(row_binding_member s tx _ fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))
as(pre & item & post & Eq & ([_ Slot] & Bytes & Stride));
change(gas_cell s tx 8=Word(table_address item))in Slot;rewrite Read in Slot;injection Slot as EqTab;
assert(I:In item fresh)by(rewrite Eq;apply in_elt);
destruct(proj1 Group item (in_or_app _ _ _ (or_intror I)))as(Ready & _);
rewrite EqTab in View;try rewrite EqTab in C;
destruct(resident_read_owned s hp item ks ns key x Ready Bytes Stride View ltac:(first[left;exact C|right;exact C]))
as[(b & len & Seg & W)|Q];
[exists b,len;split;[right;right;exists item;repeat split;assumption|exact W]|
destruct(Query x Q)as(b & len & E & W);exists b,len;split;[right;left;exact E|exact W]].
destruct C as(j & J & ->).
destruct(row_binding_member s tx _ fresh (Build_record_table 16 20 24 32) Tx (or_intror(or_introl eq_refl)))
as(pre & item & post & Eq & ([_ Slot] & Bytes & Stride)).
change(gas_cell s tx 16=Word(table_address item))in Slot;rewrite Over in Slot;injection Slot as ->.
assert(I:In item fresh)by(rewrite Eq;apply in_elt).
assert(Seg:instance_segments item(table_address item)88)by(left;auto).
destruct(proj1 Group item (in_or_app _ _ _ (or_intror I)))as(Ready & _).
destruct(instance_span s hp item _ _ Ready Seg)as(_ & Bound).
exists(table_address item),88;split;[right;right;exists item;repeat split;assumption|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem sender_after_block_mark (s t:state 64 F) key ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->mapped s ->
has_word s(strlit "addr")key ->query_owned extra key ->sender_read_before_edit s tx key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
sender_read_before_edit t tx key.
Proof.
intros L M A Q S Run.
pose proof L as((hp & old & fresh & Ptr & Al & Limit & BsFit & TxFit & Bs & Ts & Block & _) & _).
destruct(row_binding_member s bs _ old account_index_table Block ltac:(apply in_or_app;right;left;reflexivity))
as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & v & addr & Entry & Exit & Bind & T & K & V & Body).
unfold has_word in A,Bind;rewrite A in Bind;injection Bind as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Le:ordinary_mark_layout bs pl rows count bo arr tx log buf extra en)
by(change(ordinary_mark_layout bs pl rows count bo arr tx log buf extra(state_frame en));rewrite Entry;exact L).
assert(Fe:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
refine(sender_read_carry s t tx key _ D E _ S).
- change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals(state_frame s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(setter_layout_globals en fin hp v Me Pe Al Limit Body));right;left;reflexivity.
- intros tab ks ns overlay R O View x Cell.
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(sender_block_set_keeps en fin (table_address item) key (n2w 1) v Le Fe Me T K V Q Body).
change(transaction_peer_cell(state_frame en)x);rewrite Entry.
apply(sender_cells_peer (state_frame s) key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia) Q R O View x Cell).
Qed.
End Peers.
End Qz1882.

Module Qz1883.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz187f Qz1866 Qz149d Qz187c Qz681 Qz5c7 Qz40c Qz186 Qz17c Qz598 Qz176c Qzdeb Qz157 Qz63 Qz15a Qz956 Qz553.
Definition marked_sender_read {F}(s:state 64 F) tx key:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab ks ns,leaf_table_slot s tx 8 tab /\singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key /\
memory s(node_field_word ns(n2w 1)(n2w 8))=Word(n2w 1).
Definition sender_overlay_present {F}(s:state 64 F)tx key:=
marked_sender_read s tx key /\exists tab ks ns,leaf_table_slot s tx 16 tab /\singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key.
Lemma present_sender_pair {F}(s:state 64 F)tx key protect:
sender_overlay_present s tx key ->sender_protected_pair s key protect.
Proof.
intros((Ts & r & ks & ns & Sr & V & Lane) & o & ok & onode & So & O).
exact(marked_singleton_pair s tx r o key ks (n2w 24) ns (n2w 1) ok (n2w 24) onode (n2w 1) protect Ts Sr So V Lane O).
Qed.
Section Overlay.

Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row := (Build_record_table 16 20 24 32).
Lemma overlay_set_keeps_read (s t:state 64 F) tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
gas_cell s tx 16=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall readtab ks ns,leaf_table_slot s tx 8 readtab ->singleton_sender_view s readtab ks(n2w 24)ns(n2w 1)key ->
(forall x,singleton_sender_cells readtab ks(n2w 24)ns(n2w 1)key x \/x=node_field_word ns(n2w 1)(n2w 8) ->
memory t x=memory s x) /\(forall off,off<=64 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros L;pose proof(proj1 L)as Active;destruct L as((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart).
intros Slot M T K V (Fit & Covered) Run readtab ks ns Read View.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
set(readrow:=Build_record_table 8 20 24 32).
destruct(row_binding_member s tx _ fresh readrow Tx (or_introl eq_refl))as(xs & q & ys & ReadList & ([_ ReadSlot] & Bytes & Stride)).
change(gas_cell s tx 8=Word(table_address q))in ReadSlot;rewrite (proj2 Read) in ReadSlot;injection ReadSlot as EqRead.
assert(Iq:In q fresh)by(rewrite ReadList;apply in_elt).
destruct(proj1 Group q (in_or_app _ _ _ (or_intror Iq)))as(Ready & _).
assert(Diff:readtab<>tab).
{ apply(active_distinct_transaction_slots s bs pl rows count bo arr tx log builder 0%nat 1%nat readrow row readtab tab
Active eq_refl eq_refl ltac:(discriminate) (proj2 Read) Slot). }
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh row Tx Member)
as(pre & item & post & Eq & ([_ Field] & Size & Str)).
change(gas_cell s tx 16=Word(table_address item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(set_group_member s t hp combined (old++pre) item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c & n & E & C);exists c,n;split;[left;right;exact E|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M ltac:(rewrite <-Addr;exact T) K V Run)as(_ & _ & _ & _ & _ & _ & Keep).
split.
- intros x Cell;rewrite EqRead in View;try rewrite EqRead in Cell.
destruct(resident_read_owned s hp q ks ns key x Ready Bytes Stride View Cell)as[(b & len & Seg & W)|Q].
+ apply(Keep b len x);[right;exists q;split;[|exact Seg]|exact W].
rewrite Eq in Iq;apply in_app_or in Iq as[Aq|[Same|Bq]].
* apply in_or_app;left;apply in_or_app;right;exact Aq.
* subst q;congruence.
* apply in_or_app;right;exact Bq.
+ destruct(Covered x Q)as(b & len & E & W);apply(Keep b len x);[left;right;exact E|exact W].
- intros j J;unfold gas_cell;apply(Keep tx 72);[left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem first_overlay_set (s t:state 64 F) tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->
sender_read_before_edit s tx key ->aligned 3 key ->gas_cell s tx 16=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sender_overlay_present t tx key.
Proof.
intros Group (Ts & readtab & overlay & top & rk & rn & Read & Over & View & Lane & EndO & Low & O)
KeyAlign Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as <-.
destruct(O)as(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *;pose proof(proj1 Q)as Fit.
pose proof Layout as((Lo & NR & Lim) & Base & KN & _).
assert(Out:forall j,j<20 ->outside_table tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,byte_offset_value by lia.
apply aligned_w2n in KeyAlign;change(w2n key mod 8=0)in KeyAlign;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite byte_offset_value by(pose proof(w2n_lt ns);unfold cap in *;lia);unfold cap in *;lia. }
destruct(empty_sender_set_member s t tab(n2w 1)24 ks ns ord(n2w 0)cap (Word value)key ret
M T K V ltac:(discriminate) Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Layout Out Fit (or_introl Sep) Run)as(Ov & Value).
destruct(overlay_set_keeps_read s t tab key value ret Group Slot M T K V Q Run readtab rk rn Read View)as(Keep & Header).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
pose proof Group as((hp & old & fresh & Ptr & A & Limit & _) & _).
destruct(setter_layout_globals s t hp ret M Ptr A Limit Run)as(Globals & _).
split.
- split;[rewrite Globals by(right;left;reflexivity);exact Ts|exists readtab,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ks,ns;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|exact Ov].
Qed.
End Overlay.
End Qz1883.

Module Qz1884.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz187f Qz1866 Qz149d Qz187c Qz681 Qz5c7 Qz40c Qz186 Qz17c Qz598 Qz176c Qzdeb Qz157 Qz63 Qz15a Qz956 Qz553.
Import Qz1883 Qz958 Qz67f.
Import Qz1819 Qzd57.
Section Carry.
Context {F:Type}(bs pl rows count bo arr tx log buf key:word 64).
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation solo := (sender_regions(fun _ _=>False)key).
Local Abbreviation peer := (transaction_peer_cell bs pl rows count bo arr tx log buf solo (F:=F)).
Lemma sender_record_peer (s:state 64 F) j:
w2n tx+72<dimword 64 ->j<=64 ->peer s (tx+n2w j)%w.
Proof.
intros Fit J hp old fresh Ptr Bl Tr Gr;exists tx,72;split;[left;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma sender_resident_peer (s:state 64 F) off tab ks ns x:
In (Build_record_table off 20 24 32)tx_rows ->
leaf_table_slot s tx off tab ->singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->
query_owned solo key ->
singleton_sender_cells tab ks(n2w 24)ns(n2w 1)key x \/x=node_field_word ns(n2w 1)(n2w 8) ->peer s x.
Proof.
intros Member [_ Slot] View [_ Query] C hp old fresh Ptr Bl Tr Gr.
destruct(row_binding_member s tx _ fresh _ Tr Member)as(xs & q & ys & Eq & ([_ Field] & Bytes & Stride)).
change(gas_cell s tx off=Word(table_address q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In q fresh)by(rewrite Eq;apply in_elt).
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & _).
rewrite Addr in View,C.
destruct(resident_read_owned s hp q ks ns key x Ready Bytes Stride View C)as[(b & len & Seg & W)|Q].
- exists b,len;split;[right;right;exists q;auto|exact W].
- destruct(Query x Q)as(b & len & E & W);exists b,len;split;[right;left;exact E|exact W].
Qed.
Lemma sender_present_transport (s t:state 64 F):
w2n tx+72<dimword 64 ->query_owned solo key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,peer s x ->memory t x=memory s x) ->sender_overlay_present s tx key ->sender_overlay_present t tx key.
Proof.
intros Fit Q G D E Keep ((Ts & r & rk & rn & [Dr Sr] & Vr & Lane) & o & ok & onode & [Do So] & Vo).
assert(Frame:forall j tab ks ns,In(Build_record_table j 20 24 32)tx_rows ->j<=64 ->leaf_table_slot s tx j tab ->
singleton_sender_view s tab ks(n2w 24)ns(n2w 1)key ->leaf_table_slot t tx j tab /\
singleton_sender_view t tab ks(n2w 24)ns(n2w 1)key /\
memory t(node_field_word ns(n2w 1)(n2w 8))=memory s(node_field_word ns(n2w 1)(n2w 8))).
{ intros j tab ks ns Member J Slot View.
pose proof(sender_resident_peer s j tab ks ns)as Geo.
split;[split;[rewrite D;exact(proj1 Slot)|unfold gas_cell;rewrite Keep by(apply sender_record_peer;assumption);exact(proj2 Slot)]|].
split;[apply(singleton_view_frame s t _ _ _ _ _ _ D E);[intros x C;apply Keep;apply(Geo x Member Slot View Q (or_introl C))|exact View]|].
apply Keep;apply(Geo _ Member Slot View Q (or_intror eq_refl)). }
destruct(Frame 8 r rk rn (or_introl eq_refl) ltac:(lia) (conj Dr Sr) Vr)as(Sr' & Vr' & L).
destruct(Frame 16 o ok onode (or_intror(or_introl eq_refl)) ltac:(lia) (conj Do So) Vo)as(So' & Vo' & _).
split;[split;[rewrite G;exact Ts|exists r,rk,rn;split;[exact Sr'|split;[exact Vr'|congruence]]]|exists o,ok,onode;auto].
Qed.
Theorem sender_peer_extent (s:state 64 F)(extra:word 64->N->Prop) hp:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->heap_ptr_at s hp ->extra key 24 ->
w2n log+journal_bytes<=w2n tx ->w2n tx<=w2n key ->
forall x,peer s x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+journal_bytes).
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Hp Own Before After x Geo.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End).
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(_ & Bound).
assert(Away:segment_apart log journal_bytes b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;left;right;auto|exact Seg]. }
unfold segment_apart in Away;lia.
Qed.
End Carry.
End Qz1884.

Module Qz1885.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz187f Qz1866 Qz149d Qz187c Qz681 Qz5c7 Qz40c Qz186 Qz17c Qz598 Qz176c Qzdeb Qz157 Qz63 Qz15a Qz956 Qz553.
Import Qz1883 Qz958 Qz67f.
Import Qz1819 Qzd57.
Import Qz1884.
Definition sender_phase {F}(live:bool)(s:state 64 F)tx key:=
if live then sender_overlay_present s tx key else sender_read_before_edit s tx key.
Lemma sender_phase_older {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra hp key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->heap_ptr_at s hp ->extra key 24 ->aligned 3 key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Hp Own Al G D E Keep Phase.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(instance_span s hp q b len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz1885.

Module Qz1886.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.

Import Qz1823 Qz1822 Qz14f4 Qz9f7.

Import Qz17fc Qzdf9 Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qza4 Qzae6 Qz1562.
Import panLang.
Import Qz3 Qz993 Qz994 Qz66d.
Local Abbreviation body:=(function_body guestFn_get_code).

Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz992 Qz6b1 Qz889.
Import Qz187f Qz1866 Qz149d Qz187c Qz681 Qz5c7 Qz40c Qz186 Qz17c Qz598 Qz176c Qzdeb Qz157 Qz63 Qz15a Qz956 Qz553.
Import Qz1883 Qz958 Qz67f.
Import Qz1819 Qzd57.
Import Qz1884.
Import Qz1885.
Lemma sender_phase_between {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory t x=memory s x) ->sender_phase live s tx key ->sender_phase live t tx key.
Proof.
intros ((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=sender_regions(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply allocated_sender_query;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,transaction_peer_cell bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply(Keep hp Hp).
2:{ destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(instance_span s hp q b len (proj1(proj1 Gr q (in_or_app _ _ _ (or_intror I)))) Seg);lia. }
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q (in_or_app _ _ _ (or_intror I)))as(Ready & Sep).
destruct(instance_span s hp q b len Ready Seg)as(B & Top).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
destruct live.
- exact(sender_present_transport bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia) Q G D E Cells Phase).
- refine(sender_read_carry s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(sender_cells_peer bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia) Q R O Vw x X).
Qed.
End Qz1886.

Module Qz1887.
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
Import Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qzfe5.
Import Qzfe7 Qz172.
Import Qz1092.
Import Qz1093 Qz1565 Qz248 Qz19b Qzbe8 Qz34f Qz320 Qzb19 Qz1091 Qz5f2 Qz196 Qzfe2 Qz2f4.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz17f6 Qz3ad.
Import Qz181a Qz181e Qz5f Qz10e1 Qzbe9 Qz65 Qz17f7 Qzbe5 Qz1a3 Qzbe7 Qz16cc.
Import Qz17f8 Qz17de Qz17e8 Qz17f5 Qz17e9 Qz17dd Qz1097 Qz1741 Qz1d Qz14f7 Qz17e7 Qz45b Qz14f6 Qzd55 Qz2f5 Qz2a3 Qz1737 Qzdf8 Qz181f Qz181b Qz173e Qz4b2 Qz461 Qz1740.
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Import Qz16a0 Qz5ea Qz109f.
Definition price_family:=Eval vm_compute in fwd_iter 16 [strlit "calculate_blob_gas_price"].
Definition price_member f:=memb f price_family.
End Qz1887.

Module Qz1888.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1887 Qz16a0 Qz17f5 Qzca8 Qz99b Qz1569 Qz46b Qzcef Qz99a Qz147d Qz2f5 Qz29d Qz1306 Qzd56.
Local Abbreviation body:=(blob_price_body).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example keep_names:writer_keys_ok price_member names body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_admission_price input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body s ->
w2n bs<=floor ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall a,w2n bs<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzcef.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzcef.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(blob_price_high_words start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(active_table_frame s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))
Dom Byte (fun a L _=>High a L)). }
split;[exact(ordinary_mark_layout_older s t bs pl rows n bo arr tx log buf extra h h Layout Grp H Ht (N.le_refl _) Dom Byte (fun a L _=>High a L))|].
split;[|exact High].
exact(scan_catalog_above_block s t bs pl rows n bo arr tx log buf cell dir floor h h Ms Group Scan Floor H Ht A ltac:(lia)
Dom Byte (fun a L _=>High a L)(fun nm I=>Names nm (or_intror I))).
Qed.
End Qz1888.

Module Qz1889.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_admission_suffix_regions (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v) ->
(forall u v r,reached checked_account_tail s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros pair D start Out Site Floor Cell Buf Early End Own DataWatch CodeWatch PriceWatch Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(DataWatch u v (f_equal (@memory _ _)Fr) W)]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code_regions input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Cell Buf Early End Own L Scan Exec)as(Lz & Cz & Words);exact(conj Lz(conj Cz(CodeWatch en z val Inner Me L W Exec Words))).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);exact(conj Lz(conj Cz(PriceWatch en z val Seen Exec L Keep W))).
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);exact(conj Lz(conj Cz(DataWatch en z (f_equal fst Data) W))). }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
Theorem ordinary_admission_suffix_words input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(block_key_address bs) ->regions(block_key_address bs)64) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->contained_word b len a ->w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->
memory t a=memory s a.
Proof.
intros D start Out Site Floor Cell Buf Early End Own Run L C.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->contained_word b len a ->
w2n bs<=w2n a ->w2n(block_key_address bs)+52<=w2n a ->memory v a=memory s a).
apply(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A (or_intror Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Words W b len a O A Lo Hi.
rewrite(Words a Lo);exact(W b len a O A Lo Hi).
- exact Run.
- exact(conj L(conj C(fun _ _ _ _ _ _ _=>eq_refl))).
Qed.

Theorem ordinary_admission_suffix_calls (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v r,reached checked_account_tail s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Init.
refine(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End _ DataWatch _ PriceWatch Run Init).
- intro Low;left;split;[apply Qzdf9.active_key_region|exact Low].
- intros u v r R Mu L W Exec _;exact(CodeWatch u v r R Mu L W Exec).
Qed.

Theorem ordinary_admission_suffix_observed (watch:state 64 HostMemory.HostMemory->Prop) input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v,ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Initial.
exact(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key
D Out Site Floor Cell Buf Early End DataWatch CodeWatch (fun u v r _ _ L Keep W=>PriceWatch u v L Keep W) Run Initial).
Qed.
End Qz1889.

Module Qz188a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz2c8 Qz34f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Local Abbreviation check := (function_body guestFn_check_transaction).



Local Example check_decl:FLOOKUP guest_table(strlit "check_transaction")=
Some([(strlit "tx",One);(strlit "sender",One)],(check,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma check_sender_argument {F}(s:state 64 F) vs pc ls rt:
code s=guest_table ->extra.OPT_MMAP(eval s)tx_args=Some vs ->
lookup_code(code s)(strlit "check_transaction")vs=Some(pc,(ls,rt)) ->
FLOOKUP ls(strlit "sender")=FLOOKUP(locals s)(strlit "sender").
Proof.
intros Code;unfold tx_args;cbn [extra.OPT_MMAP eval loc].
destruct(FLOOKUP(locals s)(strlit "tx"))as[x|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "sender"))as[y|];[|discriminate].
intros [= <-] Look;unfold lookup_code in Look;rewrite Code,check_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate];reflexivity.
Qed.

Theorem price_check_path input ctxt s0 k out p e lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
exists bound en z value,child_run admission_binding p after_check bound /\
caller_path environment_mark environment_allocation e after_check bound /\
reached output_init out check en /\evaluate(check,en)=(Some(panSem.Return value),z) /\lower<=clock z /\
state_frame en=state_frame p /\state_frame bound=state_frame z /\
FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender") /\
FLOOKUP(locals bound)(strlit "sender")=FLOOKUP(locals p)(strlit "sender").
Proof.
intros D start Out Site Path Cut.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
eexists;exists en,z,value;exact(conj Edge(conj Tail(conj Here(conj Run(conj (N.le_trans _ _ _ Cut Time)(conj eq_refl(conj eq_refl(conj Slot eq_refl)))))))).
Qed.
End Qz188a.

Module Qz188b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz2f5 Qz3 Qz890 Qzaea Qz99a.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Import Qz17fc Qz1873 Qz1577.
Theorem ordinary_optional_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout bs pl rows n bo arr tx log buf extra(F:=HostMemory.HostMemory)).
set(Scan:=fun u=>withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell directory floor (F:=HostMemory.HostMemory)).
refine(proj2(proj2(owned_catalog_optional_observer extra (fun u=>Layout u /\Scan u /\storage_root_cells tx storage u)
_ _ _ s t addr rv Ms (conj L(conj C Empty)) Q Addr _ Run))).
- intros u v Frame (Lu & Cu & E);split;[change(Layout(state_frame v));rewrite Frame;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(storage_root_cells tx storage (state_frame v));rewrite Frame;exact E.
- intros u v a Mu (Lu & Cu & E) Qu A Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv (ordinary_transaction_mark_storage bs pl rows n bo arr tx log buf storage extra u v a Mu Lu A Qu Mark E))).
- intros u v a r Mu (Lu & Cu & E) Qu A Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a r Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv (ordinary_record_mark_storage bs pl rows n bo arr tx log buf storage extra u v a r Mu Lu A Qu Mark E))).
- intros u v r Here (Lu & Cu & E) Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ At Here)as Full.
destruct(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D Full Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & _).
split;[exact Lv|split;[exact Cv|]].
pose proof Lu as((h & _ & _ & Hp & _ & High & _) & _).
apply(storage_root_older bs pl rows n bo arr tx log buf storage extra u v h Lu Hp Low Above E).
intros x Lo End;apply(witness_word_kept u v x r (path_code _ _ (proj1 M) _ _ Full));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v h nib x lower r D Full Hp High End Nu ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
Qed.
End Qz188b.

Module Qz188c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Import Qz17fc Qz1557 Qzae9 Qzc2c Qzde9 Qz1471 Qz437 Qz3 Qza12 Qz2a0 Qz29d Qz60.
Local Abbreviation account := (function_body guestFn_get_account).
Import Qz186d Qz1873 Qz188b Qz196.
Theorem ordinary_account_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start account s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(ordinary_optional_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr storage v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time Low Above Empty)as Ez.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time)as(Lz & Cz & _).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
change(storage_root_cells tx storage (state_frame t));rewrite Result;change(storage_root_cells tx storage mid).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Ez].
assert(E:reached Qz1d.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
exact(storage_root_older bs pl rows n bo arr tx log buf storage extra b mid hp Lb Ptr Low Above Ez (fun a _ H=>Keep a H)).
Qed.
End Qz188c.

Module Qz188d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz2a0 Qz29d.
Import Qz1889 Qz1878 Qz751 Qz195.
Import Qz188a Qz146f.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Definition second_account_tail:=match second_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example shape_checks:first_before mark environment_mark after_check=Some second_account_site /\
arithmetic_prefix mark after_check=true /\spine_slot mark(strlit "sender")after_check=true /\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]second_account_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz188c Qz1873 Qz161.
Theorem second_account_regions input ctxt s0 k out p e lower key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
has_word p(strlit "sender")key ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor (regions:word 64->N->Prop),
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall b len a,regions b len ->contained_word b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qzdf8.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+ intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+ intros storage Below Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia) Below Above Ee).
Qed.
End Qz188d.

Module Qz188e.
Import alignment.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz185c Qz162 Qz67b Qz1869 Qz1737 Qz17e8 Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Import Qz1736 Qz1819 Qz1885 Qz1886 Qz1883 Qz186b Qzb06 Qzb38 Qz1880 Qz188d Qz2f5 Qz17dc.
Example environment_sender_slots:
spine_slot environment_mark(strlit "sender")second_account_tail=true /\
spine_slot mark_msg(strlit "sender")environment_allocation=true /\
keeps_key(strlit "ts")preserves_transaction_pointer environment_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem sender_at_creation {F}(start e a u:state 64 F)bs pl rows count bo arr tx log buf key (mv:word 64) extra:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->reached msg_node a creation_branch u ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
ordinary_mark_layout bs pl rows count bo arr tx log buf extra e ->extra key 24 ->aligned 3 key ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n key ->has_word e(strlit "sender")key ->
sender_overlay_present e tx key ->has_word u(strlit "sender")key /\sender_overlay_present u tx key.
Proof.
intros M B At Path Site Bound Sender Keep Layout Own Al Floor Key Name Present.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ R Site)as All.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(path_mapped _ _ _ _ Me All)as Mu.
destruct environment_sender_slots as(_ & Slot & Ts).
split;[unfold has_word;rewrite Sender,(spine_slot_sound _ _ _ _ _ _ Path Slot);exact Name|].
apply(sender_phase_between e u bs pl rows count bo arr tx log buf extra key true Layout Own Al Key);[| | | |exact Present].
- exact(proj2(reached_keeps_key _ _ (proj1 message_transaction_pointer) _ _ _ _ (proj1 Me) Ts All)).
- rewrite(proj2 Mu);exact(eq_sym(proj2 Me)).
- exact(Qzdf8.reached_byte_order _ _ _ _ All).
- intros h H x Above Below.
pose proof Layout as((hp & old & fresh & Ptr & _ & Lim & _) & _).
unfold heap_ptr_at in Ptr;pose proof H as H';unfold heap_ptr_at in H';rewrite H' in Ptr;injection Ptr as <-.
rewrite(Keep x ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia) ltac:(pose proof(Bound h H);lia)).
exact(environment_message_word e a h _ _ x Me H Lim (initialized_environment_sponge start e M B At) Path ltac:(lia) Below).
Qed.
End Qz188e.

Module Qz188f.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz4be Qz4bf Qz431 Qz31f Qz1853 Qz17f9 Qz17f8 Qzb06.
Section Route.
Variable mark:prog 64->bool.
Variable allowed:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Fixpoint binding_route_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>mark p &&allowed f &&excludes_site mark allowed q
|seq_first::r,Seq a b=>negb(mark p) &&excludes_site mark allowed b &&binding_route_check r a
|seq_second::r,Seq a b=>negb(mark p) &&excludes_site mark allowed a &&binding_route_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(mark p) &&binding_route_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(mark p) &&allowed f &&binding_route_check r b
|_,_=>false end.
Theorem binding_route_sound {F} ds:forall p(s w:state 64 F) q,binding_route_check ds p=true ->code s=guest_table ->reached p s q w ->mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[binding_route_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
End Route.
Definition address_table_path:=binding_tail::List.repeat seq_second 7.
Example address_table_check:
forallb(excluded_entry aa_binding preserves_transaction_pointer)(functions guestAst)=true /\
binding_route_check aa_binding preserves_transaction_pointer address_table_path msg_node=true /\aa_binding aa_node=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_address_table {F}(a sn:state 64 F):
code a=guest_table ->reached msg_node a aa_node sn ->follows_route address_table_path msg_node a aa_node sn.
Proof.
destruct address_table_check as(Closed & Path & Mark);intros C R.
exact(binding_route_sound _ _ Closed _ _ _ _ _ Path C R Mark).
Qed.
End Qz188f.

Module Qz1890.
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
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Definition record_store_offset key(p:prog 64):option(word 64*exp 64):=match p with
|Store(Op asm.Add[Var Local k;Const off])rhs=>if decide(k=key) then Some(off,rhs)else None
|_=>None end.
Lemma record_store_offset_sound key p off rhs:record_store_offset key p=Some(off,rhs) ->p=Store(increment key off)rhs.
Proof.
destruct p;try discriminate;intros Found;unfold record_store_offset in Found.
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v eqn:? in Found;try discriminate end;
try (destruct(decide _)as[->|]in Found;[|discriminate]);injection Found as <- <-;unfold increment;congruence.
Qed.
Fixpoint record_store_prefix(n:nat)(key:mlstring)(bytes:N)(mark:prog 64->bool)(p:prog 64):option(prog 64):=
match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match record_store_offset key put with Some(off,_)=>if w2n off<?bytes then record_store_prefix rest key bytes mark tail else None|None=>None end
|_=>None end end.
Theorem record_store_prefix_word {F} n key bytes mark p tail:
record_store_prefix n key bytes mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->has_word s key base ->w2n a<w2n base ->w2n base+bytes<dimword 64 ->
evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u /\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s /\globals u=globals s /\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn [record_store_prefix];intros Found s cut base a M K Low Fit Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
cbn [before_mark]in Run;rewrite Off in Run;destruct(seq_done _ _ _ _ Run)as(mid & Put & Rest).
pose proof(record_store_offset_sound _ _ _ _ Id)as ->.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;lia).
destruct(mapped_store_effect_before _ _ _ _ _ a None M (increment_eval s _ _ w K) ltac:(rewrite D;lia) Put)as(L & G & W).
assert(Km:has_word mid key base)by(unfold has_word;rewrite L;exact K).
destruct(IH _ Found mid cut base a (mapped_preserved _ _ _ _ Put M) Km Low Fit Rest)as(u & Site & E & Lu & Gu & Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
End Qz1890.

Module Qz1891.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz973 Qz972 Qz6b5 Qzdb Qz3 Qzd0f Qz17 Qz2ff Qz7e Qzefd Qzd6c Qz1571 Qz5 Qz67b Qzded Qzd6b Qz1 Qz680 Qzdea Qz9fd Qz6b0 Qz162 Qz9f7 Qz9fa Qz889 Qz4b.
Open Scope N_scope.

Import Qze1d Qze55 Qz73d Qz4d6 Qz5f Qze58.
Import panProps.
Local Opaque evaluate guest_table.




Import panLang.
Import SourceSemantics.
Import Qz437 Qz22 Qz1d Qz19d Qz1a3 Qz9c1 Qz865 Qz869 Qz743 Qz1a2 Qz4da Qz4be Qz4bf Qz2f0 Qz63.
Local Opaque guestAst.
Local Definition fields(p:prog 64):=match p with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
End Qz1891.

Module Qz1892.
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
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1820.
Import Qz1854 Qz17 Qz46 Qz1b Qz191 Qz1a3.
Import Qz5f2 Qz4d Qz1890 Qz4be Qz4bf.
Theorem record_stores_keep_older_cells {F} n key bytes mark p tail:
record_store_prefix n key bytes mark p=Some tail ->forall(s u:state 64 F)base,
follows_route (List.repeat seq_second n) p s tail u ->
mapped s ->has_word s key base ->w2n base+bytes<dimword 64 ->
locals u=locals s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
revert p;induction n as[|n IH];intros p;cbn[record_store_prefix];intros Found s u base Path M K Fit.
- destruct Path as(_ & ->);auto.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(record_store_offset key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
destruct Path as(q & mid & [= <-] & Edge & Tail).
apply seq_child_cases in Edge as[(Eq & ->)|(Eq & Put)];[exact(IH _ Found s u base Tail M K Fit)|].
pose proof(record_store_offset_sound _ _ _ _ Id)as Shape;subst p1.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply frame_slot_offset;lia).
destruct(store_keeps_bindings _ _ _ _ Put)as(Loc & Glob).
assert(Km:has_word mid key base)by(unfold has_word;rewrite Loc;exact K).
destruct(IH _ Found mid u base Tail (mapped_preserved _ _ _ _ Put M) Km Fit)as(L & G & Dom & Byte & Older).
destruct(evaluate_invariants _ _ _ _ Put)as(D0 & _ & B0 & _).
split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]].
intros cell Low;rewrite Older by exact Low.
exact(proj2(proj2(mapped_store_effect_before _ _ _ _ _ cell None M (increment_eval s _ _ w K) ltac:(rewrite D;lia) Put))).
Qed.


Import SourceSemantics.
Import Qz1891 Qz4da Qz162 Qze5 Qz4b Qz5f Qze1d Qze55 Qz9f7 Qzdea Qzd6c Qz9fd Qz67b Qz869 Qz22 Qz2ff.
End Qz1892.

Module Qz1893.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qz1853 Qz4be Qz1048 Qz1854 Qzdb Qz46 Qz19d Qz7e Qz17 Qz22 Qz19b Qz162 Qz31f Qz1 Qz29f Qz17f9.
Open Scope N_scope.

Local Definition not_store(p:prog 64):=match p with Store _ _=>false|_=>true end.
Local Lemma initial_store_frame {F}(l:list(N*exp 64))k ds(s t:state 64 F) target mv cell:
not_store k=true ->mapped s ->has_word s(strlit "m")mv ->
(forall off e,List.In(off,e)l ->w2n cell<w2n mv+off<dimword 64) ->
follows_route(List.repeat seq_second(List.length l)++ds)(seq_stores l k)s target t ->
exists u,mapped u /\locals u=locals s /\memory u cell=memory s cell /\follows_route ds k u target t.
Proof.
revert s;induction l as[|[o e]l IH];intros s K M Msg Bounds Path.
- exists s;auto.
- cbn[List.length List.repeat List.app seq_stores]in Path.
assert(Diff:m_store o e<>seq_stores l k).
{ destruct l as[|[j val]l];cbn[seq_stores];[intros <-;discriminate K|discriminate]. }
destruct(route_after_seq _ _ _ _ _ _ Path Diff)as(mid & Put & Rest).
destruct(Bounds o e(or_introl eq_refl))as(Lo & Hi).
destruct(mapped_store_effect_before _ _ _ _ _ cell None M (increment_eval s _ _ (n2w o) Msg)
ltac:(rewrite off_word by exact Hi;exact Lo) Put)as(L & G & Word).
destruct(IH mid K(mapped_preserved _ _ _ _ Put M) ltac:(unfold has_word;rewrite L;exact Msg)
(fun off rhs In=>Bounds off rhs(or_intror In)) Rest)as(u & Mu & Loc & Keep & End).
exists u;split;[exact Mu|split;[congruence|split;[congruence|exact End]]].
Qed.

Local Definition leading_fields:=List.firstn 3 msg_store_list.
Local Definition trailing_fields:=List.skipn 4 msg_store_list.
Local Definition after_target:=seq_stores trailing_fields aa_node.
Local Definition target_store:=m_store 24(tx_load 152).
Local Example target_fields:msg_cont=seq_stores leading_fields(Seq target_store after_target).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_target_store {F}(s sn:state 64 F) mv tx r:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "tx")tx ->
w2n tx+160<=w2n mv ->w2n mv+176<dimword 64 ->gas_cell s tx 152=Word r ->
follows_route(List.repeat seq_second 7)msg_cont s aa_node sn ->gas_cell sn mv 24=Word r.
Proof.
intros M Msg Tx Fit Limit Cell Route.
assert(Old:w2n(tx+n2w 152)%w=w2n tx+152)by(apply off_word;lia).
assert(Field:w2n(mv+n2w 24)%w=w2n mv+24)by(apply off_word;lia).
rewrite target_fields in Route.
destruct(initial_store_frame leading_fields (Seq target_store after_target) (seq_second::List.repeat seq_second 3)
s sn aa_node mv (tx+n2w 152)%w eq_refl M Msg ltac:(intros off e I;cbn[leading_fields msg_store_list List.firstn List.In]in I;
destruct I as[E|[E|[E|[]]]];injection E as <- <-;lia) Route)as(u & Mu & Lu & Older & Rest).
destruct(route_after_seq _ _ _ _ _ _ Rest ltac:(discriminate))as(v & Put & Tail).
assert(MuMsg:has_word u(strlit "m")mv)by(unfold has_word;rewrite Lu;exact Msg).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite Lu;exact Tx).
destruct(m_store_frame u v 24(tx_load 152)mv Put MuMsg (fun val Ev=>scalar_load_word _ _ _ Ev))
as(w & Eval & _ & Stored & _ & Lv & _).
pose proof(read_cell_word u _ _ _ (increment_eval u _ _ (n2w 152) Tu) Eval)as W.
rewrite Older in W;unfold gas_cell in Cell;rewrite Cell in W;injection W as <-.
destruct(initial_store_frame trailing_fields aa_node [] v sn aa_node mv (mv+n2w 24)%w eq_refl
(mapped_preserved _ _ _ _ Put Mu) ltac:(unfold has_word;rewrite Lv;exact MuMsg)
ltac:(intros off e In;cbn[trailing_fields msg_store_list List.skipn List.In]in In;
destruct In as[E|[E|[E|[]]]];injection E as <- <-;lia) Tail)as(last & _ & _ & Same & _ & ->).
unfold gas_cell;rewrite Same;exact Stored.
Qed.
End Qz1893.

Module Qz1894.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qz1893 Qz1853 Qz4be Qz4d Qz1048 Qz1854 Qzdb Qz46 Qz19d Qz7e Qz17 Qz22 Qz19b Qz162 Qz31f Qz1 Qz29f Qz17f9.
Open Scope N_scope.

Import lemmas.
Local Definition after_environment:=seq_stores(List.skipn 2 msg_store_list)aa_node.
Local Example environment_fields:msg_cont=
Seq(m_store 0(Var Global(strlit "be")))(Seq(m_store 8(Var Local(strlit "te")))after_environment).
Proof. reflexivity. Qed.

Theorem ordinary_environment_store {F}(s sn:state 64 F) mv te:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "te")te ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)msg_cont s aa_node sn ->
gas_cell sn mv 8=Word te.
Proof.
intros M Msg Te Room Route;rewrite environment_fields in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(b & First & Next).
destruct(route_after_seq _ _ _ _ _ _ Next ltac:(discriminate))as(c & Put & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as L.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ First M).
assert(Bm:has_word b(strlit "m")mv)by(unfold has_word;rewrite L;exact Msg).
assert(Bt:has_word b(strlit "te")te)by(unfold has_word;rewrite L;exact Te).
destruct(m_store_frame b c 8(Var Local(strlit "te"))mv Put Bm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Bt in Eval;injection Eval as <-;eauto))
as(w & Val & _ & Field & _ & Lc & _).
cbn[eval]in Val;rewrite Bt in Val;injection Val as <-.
assert(Off:w2n(mv+n2w 8)%w=w2n mv+8)by(apply off_word;lia).
destruct(Qz1893.initial_store_frame (List.skipn 2 msg_store_list) aa_node [] c sn aa_node mv (mv+n2w 8)%w eq_refl
(mapped_preserved _ _ _ _ Put Mb) ltac:(unfold has_word;rewrite Lc;exact Bm)
ltac:(intros o e In;cbn[msg_store_list List.skipn List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;lia) Rest)
as(last & _ & _ & Same & _ & ->).
unfold gas_cell;rewrite Same;exact Field.
Qed.
End Qz1894.

Module Qz1895.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qz1893 Qz1853 Qz4be Qz4d Qz1048 Qz1854 Qzdb Qz46 Qz19d Qz7e Qz17 Qz22 Qz19b Qz162 Qz31f Qz1 Qz29f Qz17f9.
Open Scope N_scope.

Import lemmas.
Local Definition after_sender:=seq_stores(List.skipn 3 msg_store_list)aa_node.
Local Example sender_fields:msg_cont=
Seq(m_store 0(Var Global(strlit "be")))(Seq(m_store 8(Var Local(strlit "te")))
(Seq(m_store 16(Var Local(strlit "sender")))after_sender)).
Proof. reflexivity. Qed.

Theorem ordinary_sender_store {F}(s sn:state 64 F) mv sender:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "sender")sender ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)msg_cont s aa_node sn ->
gas_cell sn mv 16=Word sender.
Proof.
intros M Msg Sender Room Route;rewrite sender_fields in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(b & First & Next).
destruct(route_after_seq _ _ _ _ _ _ Next ltac:(discriminate))as(c & Second & Tail).
destruct(route_after_seq _ _ _ _ _ _ Tail ltac:(discriminate))as(d & Put & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as Lb.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lc.
assert(Mc:mapped c)by exact(mapped_preserved _ _ _ _ Second(mapped_preserved _ _ _ _ First M)).
assert(Cm:has_word c(strlit "m")mv)by(unfold has_word;rewrite Lc,Lb;exact Msg).
assert(Cs:has_word c(strlit "sender")sender)by(unfold has_word;rewrite Lc,Lb;exact Sender).
destruct(m_store_frame c d 16(Var Local(strlit "sender"))mv Put Cm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Cs in Eval;injection Eval as <-;eauto))
as(w & Val & _ & Field & _ & Ld & _).
cbn[eval]in Val;rewrite Cs in Val;injection Val as <-.
assert(Off:w2n(mv+n2w 16)%w=w2n mv+16)by(apply off_word;lia).
destruct(Qz1893.initial_store_frame (List.skipn 3 msg_store_list) aa_node [] d sn aa_node mv (mv+n2w 16)%w eq_refl
(mapped_preserved _ _ _ _ Put Mc) ltac:(unfold has_word;rewrite Ld;exact Cm)
ltac:(intros o e In;cbn[msg_store_list List.skipn List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-;lia) Rest)
as(last & _ & _ & Same & _ & ->).
unfold gas_cell;rewrite Same;exact Field.
Qed.
End Qz1895.

Module Qz1896.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz195 Qz4da Qz73f Qz19b Qz19a Qz4be Qz1048 Qz4d Qz17 Qz1854 Qz19d Qz1 Qz46 Qzdb Qz22 Qz7f Qz3.
Open Scope N_scope.

Local Definition message_fields:=match transaction_constructor with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition after_value:=match root_after_stores with Seq _ q=>q|_=>Skip end.
Local Definition field_put offset rhs:prog 64:=Store(message_slot offset)rhs.
Local Example fields_to_gas:message_fields=
Seq(field_put 0(Var Global(strlit "be")))(Seq(field_put 8(loc "te"))
(Seq(field_put 16(loc "sender"))(Seq(field_put 24(panLang.Load One(increment(strlit "tx")(n2w 152))))gas_store_site))).
Proof. reflexivity. Qed.
Local Example gas_to_address:gas_store_site=
Seq(field_put 40(loc "mgas"))(Seq(field_put 48(loc "reservoir"))
(Seq(field_put 56(panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w 160))))after_value)).
Proof. reflexivity. Qed.
Local Opaque gas_store_site message_fields evaluate.

Theorem ordinary_funding_stores {F}(s sn:state 64 F) mv gas:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "mgas")gas ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)message_fields s after_value sn ->
gas_cell sn mv 40=Word gas /\
forall bank,has_word s(strlit "reservoir")bank ->gas_cell sn mv 48=Word bank.
Proof.
intros M Msg Gas Room Route;rewrite fields_to_gas in Route.
do 4 (let u:=fresh "after" in let put:=fresh "put" in let rest:=fresh "rest" in
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(first[discriminate|rewrite gas_to_address;discriminate]))as(u & put & rest);
let L:=fresh "same_locals" in pose proof(proj1(store_keeps_bindings _ _ _ _ put))as L;
let Mt:=fresh "mapped_next" in pose proof(mapped_preserved _ _ _ _ put M)as Mt;
clear M Route;rename Mt into M;rename rest into Route).
rewrite gas_to_address in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(v & Put40 & Tail).
destruct(route_after_seq _ _ _ _ _ _ Tail ltac:(discriminate))as(w & Put48 & Last).
assert(Diff:forall e,field_put 56 e<>after_value)by(intros e;unfold after_value,root_after_stores;discriminate).
destruct(route_after_seq _ _ _ _ _ _ Last (Diff _))as(z & Put56 & Done).
change(after_value=after_value /\ z=sn)in Done;destruct Done as[_ End];subst sn.
lazymatch type of M with mapped ?u=>assert(Ptr:has_word u(strlit "m")mv)by(unfold has_word in *;congruence);
assert(G:has_word u(strlit "mgas")gas)by(unfold has_word in *;congruence) end.
destruct(local_store_frame _ _ _ _ _ 40 Ptr G Put40)as(Lv & Field40 & _).
assert(V:has_word v(strlit "m")mv)by(unfold has_word;now rewrite Lv).
pose proof(mapped_preserved _ _ _ _ Put40 M)as Mv.
assert(Eq:forall i,i<=56 ->w2n(mv+n2w i)%w=w2n mv+i)by(intros;apply frame_slot_offset;lia).
destruct(mapped_store_effect_before _ _ _ _ _ (mv+n2w 40)%w None Mv
(increment_eval v _ _ (n2w 48) V) ltac:(rewrite !Eq by lia;lia) Put48)as(Lw & _ & Keep40).
assert(W:has_word w(strlit "m")mv)by(unfold has_word;now rewrite Lw).
assert(Keep:forall i,i<56 -> gas_cell z mv i=gas_cell w mv i).
{ intros i Bound;exact(proj2(proj2(mapped_store_effect_before w z _ _ (mv+n2w 56)%w (mv+n2w i)%w None
(mapped_preserved _ _ _ _ Put48 Mv) (increment_eval w _ _ (n2w 56) W)
ltac:(change(w2n(mv+n2w i)%w<w2n(mv+n2w 56)%w);rewrite !Eq by lia;lia) Put56))). }
split;[rewrite Keep by lia;unfold gas_cell;rewrite Keep40;exact Field40|].
intros bank B;rewrite Keep by lia.
assert(Bv:has_word v(strlit "reservoir")bank)by(unfold has_word in *;congruence).
exact(proj1(proj2(local_store_frame _ _ _ _ _ 48 V Bv Put48))).
Qed.
End Qz1896.

Module Qz1897.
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
Import Qz195 Qz192 Qz741 Qz73f Qz19b Qz194 Qz4da Qz4bf Qz4be Qz7e Qz1 Qz5 Qz3 Qz1d Qz1a3 Qz19d Qz196 Qz93e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Identify the ordinary msg_new by the same four-store prefix as the later gas binding. *)
Definition ordinary_gas_constructor:=path_mark (binding_tail::List.repeat seq_second 4) starts_message_gas.
Definition before_message:=spine_route ordinary_gas_constructor after_min_binding.
Example budget_to_constructor:
unique_route(declaration_tail::binding_tail::before_message)ordinary_gas_constructor budget_node transaction_constructor /\
slot_route(strlit "mgas")before_message after_min_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition to_message:=spine_route ordinary_gas_constructor launch_tail.
Example tail_slots:
before_message=declaration_tail::to_message /\
slot_route(strlit "execution_gas")to_message launch_tail=true /\
slot_route(strlit "mgas")to_message launch_tail=true /\
slot_route(strlit "reservoir")to_message launch_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1897.

Module Qz1898.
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
Import Qz195 Qz192 Qz741 Qz73f Qz19b Qz194 Qz4da Qz4bf Qz4be Qz7e Qz1 Qz5 Qz3 Qz1d Qz1a3 Qz19d Qz196 Qz93e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1897.

Theorem ordinary_constructor_reservoir {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start transaction_constructor s ->
exists reg bank available,has_word s(strlit "mgas")reg /\has_word s(strlit "reservoir")bank /\
has_word s(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.
Proof.
intros C At.
pose proof(proj1 budget_to_constructor)as Whole.
destruct(recover_route _ _ _ _ _ _ Whole C At)as(en & Ren & Path).
destruct(budget_origin start en C Ren)as(intrinsic & minimum & Intrinsic & Max).
change(follows_route(declaration_tail::binding_tail::before_message)budget_node en transaction_constructor s)in Path.
destruct Path as(q & b & [= <-] & BindBudget & Steps).
change(child_run(Dec(strlit "regular_budget")One(sub(Const(n2w 16777216))(RField 0(loc "intrinsic")))after_regular_budget) en after_regular_budget b)in BindBudget.
assert(BoundBudget:forall w,has_word b(strlit "regular_budget")w ->w2n w<=16777216).
{ intros w Named;inversion BindBudget;subst.
match goal with E:eval en _=Some _ |- _=>cbn[sub loc eval extra.OPT_MMAP]in E;rewrite Intrinsic in E;
change(Some(ValWord(n2w 16777216-intrinsic)%w)=Some val)in E;injection E as <- end.
unfold has_word in Named;cbn[set_var set_locals locals]in Named;rewrite FLOOKUP_UPDATE in Named;injection Named as <-.
rewrite word_sub_w2n by(apply WORD_LS;exact Max);change(16777216-w2n intrinsic<=16777216);lia. }
pose proof(proj2 Whole)as Plan.
change(unique_route(binding_tail::before_message)ordinary_gas_constructor after_regular_budget transaction_constructor)in Plan.
rewrite(proj1 tail_slots)in Plan,Steps.
assert(R:reached Qz1d.entry_call start after_regular_budget b)by(eapply reached_child;eassumption).
destruct Steps as(q & u & [= <-] & Min & p & v & [= <-] & Bank & Next).
pose proof(path_code _ _ C _ _ R)as Cb.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Plan Cb Min)
as(pc & ls & rt & val & z & (vs & Args & Lookup & _) & Run & ->).
cbn[extra.OPT_MMAP loc eval]in Args.
destruct(FLOOKUP(locals b)(strlit "regular_budget"))as[budget|]eqn:Budget;[|discriminate].
destruct(FLOOKUP(locals b)(strlit "execution_gas"))as[free|]eqn:Free;[injection Args as <-|discriminate].
rewrite Cb in Lookup;change(strlit "min")with(select_name true)in Lookup.
pose proof Lookup as Shapes;unfold lookup_code in Shapes;rewrite select_lookup in Shapes.
destruct(_ && _)%bool eqn:S in Shapes;[|discriminate].
apply andb_true_iff in S as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x aa xx Sh0 More];subst;inversion More as[|a y aa yy Sh1 End];subst.
destruct(shaped_one budget(eq_sym Sh0))as[cap ->];destruct(shaped_one free(eq_sym Sh1))as[available ->].
set(reg:=select_word true cap available)in *.
pose proof(guest_select true cap available _ _ _ (dec_clock b) z val Lookup Run)as ->.
set(u:=set_var(strlit "mgas")(ValWord reg)(set_locals(locals b)z))in *.
assert(G:has_word u(strlit "mgas")reg)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "execution_gas")available)by(unfold u,has_word;rewrite set_var_key by discriminate;exact Free).
change(child_run(Dec(strlit "reservoir")One(sub(loc "execution_gas")(loc "mgas"))launch_tail)u launch_tail v)in Bank.
inversion Bank;subst.
assert(Bv:eval u(sub(loc "execution_gas")(loc "mgas"))=Some(ValWord(available-reg)%w)).
{ cbn[sub loc eval extra.OPT_MMAP];rewrite A,G;reflexivity. }
match goal with E:eval u _=Some val |- _=>rewrite Bv in E;injection E as <- end.
set(v:=set_var(strlit "reservoir")(ValWord(available-reg)%w)u)in *.
assert(Cv:code v=guest_table)by(unfold v,u;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cb)).
destruct(proj2 tail_slots)as(Sa & Sg & Sb).
assert(Read:forall key,slot_route key to_message launch_tail=true ->FLOOKUP(locals s)key=FLOOKUP(locals v)key)
by(intros key Kept;exact(lexical_slot to_message ordinary_gas_constructor launch_tail transaction_constructor key v s (proj2(proj2 Plan)) Kept Cv Next)).
assert(Reg:has_word s(strlit "mgas")reg)by(unfold has_word;rewrite(Read _ Sg);unfold v;rewrite set_var_key by discriminate;exact G).
assert(Limit:w2n reg<=16777216).
{ refine(N.le_trans _ _ _ _ (BoundBudget cap Budget));unfold reg;rewrite selected_nat;apply N.le_min_l. }
assert(Le:w2n reg<=w2n available)by(unfold reg;rewrite selected_nat;apply N.le_min_r).
exists reg,(available-reg)%w,available;split;[exact Reg|split].
- unfold has_word;rewrite(Read _ Sb);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite(Read _ Sa);unfold v;rewrite set_var_key by discriminate;exact A|].
rewrite word_sub_w2n by(apply WORD_LS;exact Le);lia.
Qed.
End Qz1898.

Module Qz1899.
Import alignment.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz185c Qz162 Qz67b Qz1869 Qz1737 Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Import Qz1736 Qz1819 Qz1885 Qz1886 Qz1883 Qz186b Qzb06 Qzb38 Qz1880 Qz188d Qz2f5 Qz17dc.
Import Qz93e Qz1a2 Qz188f Qz1892 Qz9d9 Qz1890 Qz17de Qz17e8 Qz5bb Qz6af Qz124a Qz46.
Example message_stores_checked:
Qz1890.record_store_prefix 7(strlit "m")176(fun _=>false)msg_cont=Some aa_node.
Proof. vm_compute;reflexivity. Qed.

Lemma constructor_tail_effect {F}(s t:state 64 F)k f args tail hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->allocator_site f=true ->
(forall ls rt,~Qz7e.entry_call s f args tail ls rt) ->
child_run(DecCall k One f args tail)s tail t ->
exists pc ls rt ret z,Qz7e.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\t=set_var k ret(set_locals(locals s)z) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\
exists top,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros M H L Af Different Edge;destruct(binding_child_cases _ _ _ _ _ _ _ _ Edge)as[(ls & rt & Bad & _)|(pc & ls & rt & ret & z & E & Run & _ & ->)].
{ exfalso;exact(Different _ _ Bad). }
destruct(allocator_effect s z f args pc ls rt ret hp Af M E Run H L)as(Grow & Low & _).
exists pc,ls,rt,ret,z;exact(conj E(conj Run(conj eq_refl(conj Low Grow)))).
Qed.

Import Qz1893 Qzdb.
Import Qz1894.
Import Qz1895.
Import Qz1896 Qz1898 Qz741.
Lemma warm_binding_funding_fields {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
((forall gas,has_word a(strlit "mgas")gas ->gas_cell s1 mv 40=Word gas) /\
(forall gas reservoir,has_word a(strlit "mgas")gas ->has_word a(strlit "reservoir")reservoir ->
gas_cell s1 mv 40=Word gas /\gas_cell s1 mv 48=Word reservoir)) /\
(forall sender,has_word a(strlit "sender")sender ->gas_cell s1 mv 16=Word sender) /\
(forall te,has_word a(strlit "te")te ->gas_cell s1 mv 8=Word te) /\
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(reached_address_table a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route (List.repeat seq_second 7)msg_cont bound aa_node sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a msg_cont bound)in Binds.
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~Qz7e.entry_call a(strlit "msg_new")[]msg_cont ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(constructor_tail_effect a bound (strlit "m")(strlit "msg_new")[]msg_cont mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_stores_keep_older_cells 7 (strlit "m")176(fun _=>false) msg_cont aa_node message_stores_checked b sn mv Tail Mb
ltac:(apply bind_same) ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold heap_ptr_at in Htab;rewrite Gsn in Htab;change(heap_ptr_at z tab)in Htab.
unfold heap_ptr_at in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(heap_next_ge mv (n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(heap_ptr_at z top)in Top;unfold heap_ptr_at in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~Qz7e.entry_call sn(strlit "htab_new")(constructor_operands 20 32)aa_cont ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(constructor_tail_effect sn s1 (strlit "aa")(strlit "htab_new")(constructor_operands 20 32)aa_cont tab Ms ltac:(unfold heap_ptr_at;rewrite Gsn;exact Htab) Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split.
{ assert(Stored:forall gas,has_word a(strlit "mgas")gas ->gas_cell sn mv 40=Word gas /\
forall bank,has_word a(strlit "reservoir")bank ->gas_cell sn mv 48=Word bank).
{ intros gas Gas.
assert(G:has_word b(strlit "mgas")gas)by(unfold has_word,b;rewrite set_var_key by discriminate;exact Gas).
destruct(ordinary_funding_stores b sn mv gas Mb ltac:(apply bind_same) G
ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia) Tail)
as(Regular & Bank).
split;[exact Regular|intros bank Reserve;apply Bank;unfold has_word,b;rewrite set_var_key by discriminate;exact Reserve]. }
assert(Keep:forall field,field<=48 ->gas_cell s1 mv field=gas_cell sn mv field).
{ intros field Fld;unfold gas_cell;apply Old2;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split;[intros gas G;rewrite Keep by lia;exact(proj1(Stored gas G))|].
intros gas bank G B;rewrite !Keep by lia;exact(conj(proj1(Stored gas G))(proj2(Stored gas G)bank B)). }
split.
{ intros sender Sender;unfold gas_cell;rewrite(Old2 (mv+n2w 16)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia)).
refine(ordinary_sender_store b sn mv sender Mb ltac:(apply bind_same) _ _ Tail).
- unfold has_word,b;rewrite set_var_key by discriminate;exact Sender.
- change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros te Te;unfold gas_cell;rewrite(Old2 (mv+n2w 8)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia)).
refine(ordinary_environment_store b sn mv te Mb ltac:(apply bind_same) _ _ Tail).
- unfold has_word,b;rewrite set_var_key by discriminate;exact Te.
- change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros tx r Tx Fit Cell;unfold gas_cell;rewrite(Old2 (mv+n2w 24)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia)).
refine(ordinary_target_store b sn mv tx r Mb ltac:(apply bind_same) _ Fit _ _ Tail).
- unfold has_word,b;rewrite set_var_key by discriminate;exact Tx.
- change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- unfold gas_cell;rewrite(Older (tx+n2w 152)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt mv);lia);lia));exact Cell. }
split;[rewrite E2,set_var_key by discriminate;change(FLOOKUP(locals sn)(strlit "tx")=FLOOKUP(locals a)(strlit "tx"));rewrite Lsn;unfold b;rewrite set_var_key by discriminate;reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Lemma warm_binding_sender_fields {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall sender,has_word a(strlit "sender")sender ->gas_cell s1 mv 16=Word sender) /\
(forall te,has_word a(strlit "te")te ->gas_cell s1 mv 8=Word te) /\
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M Hp Max At Edge Tab;exact(proj2(warm_binding_funding_fields a sn s1 mv tab M Hp Max At Edge Tab)). Qed.

Theorem warmed_funding_words {F}(a site:state 64 F) mv gas reservoir:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
has_word a(strlit "mgas")gas ->has_word a(strlit "reservoir")reservoir ->
warming_header_transfer a site mv ->
gas_cell site mv 40=Word gas /\gas_cell site mv 48=Word reservoir.
Proof.
intros M H L Gas Reserve Header.
split;[apply(Header 40 (Word gas) ltac:(lia))|apply(Header 48 (Word reservoir) ltac:(lia))];
intros sn s1 tab At Edge Tab;
destruct(proj2(proj1(warm_binding_funding_fields a sn s1 mv tab M H L At Edge Tab)) gas reservoir Gas Reserve);assumption.
Qed.
Theorem warmed_funding_split {F}(start a site:state 64 F) mv:
code start=guest_table ->mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
reached Qz1d.entry_call start msg_node a ->warming_header_transfer a site mv ->
exists reg bank available,gas_cell site mv 40=Word reg /\gas_cell site mv 48=Word bank /\
has_word a(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.
Proof.
intros C M H L Origin Header.
destruct(ordinary_constructor_reservoir start a C Origin)as(reg & bank & available & G & B & A & Sum & Cap).
destruct(warmed_funding_words a site mv reg bank M H L G B Header)as(Reg & Bank).
exists reg,bank,available;exact(conj Reg(conj Bank(conj A(conj Sum Cap)))).
Qed.
Lemma warm_binding_message_fields {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall te,has_word a(strlit "te")te ->gas_cell s1 mv 8=Word te) /\
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(warm_binding_sender_fields a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma warmed_sender_word {F}(a site:state 64 F) mv sender:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->has_word a(strlit "sender")sender ->
warming_header_transfer a site mv ->gas_cell site mv 16=Word sender.
Proof.
intros M Hp Max Sender Header;apply(Header 16 (Word sender) ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(warm_binding_sender_fields a sn s1 mv tab M Hp Max At Edge Htab)sender Sender).
Qed.
Lemma warm_binding_target_words {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(warm_binding_message_fields a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma warm_binding_older_words {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(warm_binding_target_words a sn s1 mv tab M H L At Edge Tab)). Qed.
End Qz1899.

Module Qz189a.
Import alignment.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz185c Qz162 Qz67b Qz1869 Qz1737 Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Import Qz1736 Qz1819 Qz1885 Qz1886 Qz1883 Qz186b Qzb06 Qzb38 Qz1880 Qz188d Qz2f5 Qz17dc.
Import Qz188f Qz1892 Qz9d9 Qz1890 Qz17de Qz17e8 Qz5bb Qz6af Qz124a Qz46.
Import Qzdb Qz1899.
Import extra.
Definition warming_recipient_value {F}(s:state 64 F)(tab r:word 64):=
(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->memaddrs u=memaddrs s ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab).

Definition warming_recipient {F}(s:state 64 F)(tab:word 64):=exists r,warming_recipient_value s tab r.

Theorem warming_recipient_from_message_key {F}(a sn s1:state 64 F)mv tab tx key:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
has_word a(strlit "tx")tx ->aligned 3 tx ->w2n sponge_frontier<=w2n tx ->w2n tx+160<=w2n mv ->
gas_cell a tx 152=panSem.Word key ->(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx) ->
warming_recipient_value s1 tab key.
Proof.
intros M H L At Edge Tab Tx Al Floor Fit Old Bounds.
destruct(warm_binding_older_words a sn s1 mv tab M H L At Edge Tab)as(Names & Room & Keep).
assert(Off:w2n(tx+n2w 152)%w=w2n tx+152)by(apply frame_slot_offset;pose proof(w2n_lt mv);lia).
change(w2n sponge_frontier)with 2701132496 in Floor,Bounds.
split;[|intros Nz;destruct Bounds as[Z|[Lo Hi]];[contradiction|lia]].
intros u Name Dom Words.
assert(D:memaddrs u(tx+n2w 152)%w).
{ rewrite Dom,(proj2(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))).
apply(fresh_word_domain tx 152);[unfold sourceBase;lia|reflexivity|change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in L;lia|exact Al]. }
cbn[tx_load eval extra.OPT_MMAP];rewrite Name,Names,Tx.
change(mem_load One (tx+(n2w 152+n2w 0))%w (memaddrs u)(memory u)(structs u)=Some(ValWord key)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[|contradiction].
rewrite(Words (tx+n2w 152)%w ltac:(lia) ltac:(lia)),(Keep (tx+n2w 152)%w ltac:(lia));unfold gas_cell in Old;rewrite Old;reflexivity.
Qed.




Definition environment_recipient_seed {F}(e:state 64 F):=exists tx key h,
has_word e(strlit "tx")tx /\aligned 3 tx /\w2n sponge_frontier<=w2n tx /\heap_ptr_at e h /\
w2n tx+160<=w2n h /\gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx).
Example environment_tx_slot:spine_slot mark_msg(strlit "tx")environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.

Definition environment_recipient_value {F}(e:state 64 F)(key:word 64):=
(key=n2w 0 \/sourceBase<=w2n key) /\
forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=panSem.Word key.

Theorem warming_target_from_environment {F}(start e a sn s1:state 64 F)mv tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->environment_recipient_seed e ->
reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->warming_recipient s1 tab /\
seeded_recipient s1 mv(environment_recipient_value e).
Proof.
intros M B At Path H Lim Bound (tx & key & h & Tx & Al & Floor & Old & Room & Cell & K) Sn Edge Tab.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(Bound h Old)as Grow.
assert(Named:has_word a(strlit "tx")tx).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path environment_tx_slot);exact Tx. }
assert(Value:gas_cell a tx 152=panSem.Word key).
{ unfold gas_cell in *;rewrite(environment_message_word e a h _ _ _ Me Old ltac:(lia)
(initialized_environment_sponge start e M B At) Path);[exact Cell| |];
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ Me R)as Ma.
pose proof(warming_recipient_from_message_key a sn s1 mv tab tx key Ma H Lim Sn Edge Tab Named Al Floor ltac:(lia) Value K)as W.
split;[exists key;exact W|].
exists key;split;[exact(proj1(warm_binding_target_words a sn s1 mv tab Ma H Lim Sn Edge Tab)tx key Named ltac:(lia) Value)|].
split;[exact(proj1 W s1 eq_refl eq_refl (fun x _ _=>eq_refl))|].
split;[|intros other No;unfold has_word in Tx,No;rewrite Tx in No;injection No as <-;exact Cell].
destruct K as[Z|[Above _]];[now left|right;change(w2n sponge_frontier)with 2701132496 in Above;unfold sourceBase;lia].
Qed.
Theorem warming_recipient_from_environment {F}(start e a sn s1:state 64 F)mv tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->environment_recipient_seed e ->
reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->warming_recipient s1 tab.
Proof.
intros M B At Path H Lim Bound Seed Sn Edge Tab.
exact(proj1(warming_target_from_environment start e a sn s1 mv tab M B At Path H Lim Bound Seed Sn Edge Tab)).
Qed.
End Qz189a.

Module Qz189b.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz1565 Qz16cf Qz436 Qz400 Qz435.
Import Qz751 Qz185e Qz1867 Qz1866 Qz1853 Qz185c Qz162 Qz67b Qz1869 Qz1737 Qz17e8 Qz17dc Qz173e Qzdf8 Qz19b Qz17f9 Qz1741 Qz1820 Qz191 Qz248 Qz159 Qz185d Qz5f Qz60f.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab).

Definition warming_key_count {F}(a:state 64 F):=exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a /\warming_listed_rows a.

Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)).

Example ordinary_message_cuts:
first_before mark_msg process_message_binding(transaction_after_fresh false)=Some msg_node /\
first_before environment_mark mark_msg(transaction_after_fresh false)=Some environment_allocation.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz186a Qz184e Qz17e7 Qz752 Qz186b.
Import Qz188e Qzb06 Qz2f5 Qz14f7.
Import Qz1852 Qz189a.
Import Qz1899 Qzdb.

Definition warming_origin {F}(e site:state 64 F)(msg:word 64):=
exists a,caller_path mark_msg msg_node a environment_allocation e /\
reached msg_node a invoke_message site /\ mapped a /\ heap_ptr_at a msg /\
w2n msg<=w2n heap_limit /\ (forall h,heap_ptr_at e h ->w2n h<=w2n msg) /\
warming_header_transfer a site msg /\ warming_word_transfer a site msg /\
exists reg bank available,gas_cell site msg 40=Word reg /\gas_cell site msg 48=Word bank /\
has_word a(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.

Definition warmed_message_at_environment {F}(e site:state 64 F):=
forall fence,heap_ptr_at e fence ->environment_recipient_seed e ->exists msg first,
has_word site(strlit "m")msg /\warmed_message_tables site msg fence first /\warmed_recipient site msg(environment_recipient_value e) /\warming_origin e site msg.

Definition warming_state_frame {F}(e site:state 64 F):=
(exists eh top,heap_ptr_at e eh /\heap_ptr_at site top /\w2n eh<=w2n top<=w2n heap_limit) /\
reached environment_allocation e invoke_message site /\memaddrs site=memaddrs e /\be site=be e /\
forall key,key=strlit "ts" \/List.In key decoder_catalog_globals ->FLOOKUP(globals site)key=FLOOKUP(globals e)key.
End Qz189b.

Module Qz189c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qz9ec.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.

Import Qzd6a Qzd64 Qzd63 Qz1444 Qz1175 Qz1173 Qz189b Qz436 Qz1158 Qz14f7.
Lemma warmed_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
apply Keep;unfold sourceBase in *;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition caller_table_links {F}(sc:state 64 F):=
forall bs tx,FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) ->
transaction_fields_after_record sc tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field sc tx spec) /\linked_block_index sc bs.

Lemma warmed_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
warming_state_frame s t ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group ((hp & stop & H & P & Le & Top) & _ & Dom & Byte & Globals) Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite(Globals _ (or_intror(or_introl eq_refl)))in B.
rewrite(Globals _ (or_introl eq_refl))in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(warmed_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End Qz189c.

Module Qz189d.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz9fd Qzd6c Qzd78 Qz9f7 Qz14ec Qz9fc Qz1444 Qzdea Qz66d Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Open Scope N_scope.
Import Qz15fe Qze1d Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76 Qz679.
Theorem insert_linked_row_with_reusable_peers {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\truncate_row t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Q:resident_table_query(table_address r)hp(array_keys a0)(array_nodes a0)(array_order a0)
(array_capacity a0)(table_stride r)key(table_bytes r)).
{ apply resident_from_separation;[unfold table_key_width in Width;lia|exact(proj1(proj2(proj2(proj2(proj2 Lay)))))|exact Fit| |].
- intros x W;destruct(Query x W)as(b & n & O & [_ End]);pose proof(Safe b n O);lia.
- intros x W;destruct(Query x W)as(b & n & O & Own).
destruct(proj1(apart_as_segments _ _)Full b n O)as(A & B & C & D).
unfold table_regions;pose proof(contained_outside _ _ _ _ _ Own A);
pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);
pose proof(contained_outside _ _ _ _ _ Own D);tauto. }
assert(Frame:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(reusable_set_segment s t hp r key value ret(proj1 Row) H Hi M T K V Run b n x L Sz End
(proj1(apart_as_segments _ _)Full b n O) C). }
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (replace_arrays r a=r \/w2n hp<=w2n(array_keys a)) /\
truncate_row t stop(replace_arrays r a) /\apart_from(other_segments owns rows)(replace_arrays r a)).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(raise_row_bound _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(apart_relocated t _ r hp stop ns ord Full (fun b n O=>proj2(proj2(Safe b n O))) Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=replace_arrays r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qz189d.

Module Qz189e.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15c1 Qz15c2 Qzd6c Qz15b9.
Import Qz15c3.
Import Qz15c4 Qz66d.
Import Qz189d Qze1d.
Theorem linked_ordered_insertion {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall x,query_words key(table_bytes dst)x ->exists b len,other_segments owns(pre++post)b len /\contained_word b len x) ->
w2n key+table_bytes dst<=dimword 64 ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
truncate_row t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(insert_linked_row_with_reusable_peers s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz189e.

Module Qz189f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.


Import Qz1736 Qz189c Qz189e Qzd6c Qze58 Qze1d Qze55 Qzefa Qz1173 Qz1175 Qz1158 Qz1305 Qz11f5 Qz115b.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_links (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros ((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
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

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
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

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->truncate_row s hp r ->
exists q,table_address q=table_address r /\table_bytes q=table_bytes r /\truncate_row t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(replace_arrays item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(widen_truncate_row t hp stop r ltac:(lia));apply(truncate_row_segments s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(fresh_instance_is_reusable s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold gas_cell in *;rewrite(proj2 Tframe);[exact Sr|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(reusable_address_unique s hp hp br q(proj1 Rb)
(fresh_instance_is_reusable s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(gas_cell s bs 72=Word(table_address q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold gas_cell in *;rewrite(proj2 Bframe);[exact WordS|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End OrdinaryMarks.
End Qz189f.

Module Qz18a0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.


Import Qz1736 Qz189f Qz189c.

Import Qz1175 Qz1173 Qz1158 Qze1d.
Lemma caller_table_links_frame {F}(s t:state 64 F):
state_frame t=state_frame s ->caller_table_links s ->caller_table_links t.
Proof.
intros E Live bs tx B T.
change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs))in B.
change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord tx))in T.
rewrite E in B,T;destruct(Live bs tx B T)as(Fl & Links & Bl).
split;[change(transaction_fields_after_record(state_frame t)tx);now rewrite E|split].
- intros spec I;destruct(Links spec I)as(h & q & H & Sq & R).
exists h,q;split;[change(heap_ptr_at(state_frame t)h);now rewrite E|].
split;[change(gas_cell(state_frame t)tx(record_offset spec)=Word(table_address q));now rewrite E|exact(truncate_row_frame s t h q E R)].
- exact(block_index_frame s t bs E Bl).
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma admission_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
caller_table_links t.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(caller_table_links_frame fin t Exit).
exact(admission_set_links bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body).
Qed.
Lemma admission_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
caller_table_links t.
Proof.
intros M Layout Links Addr [Fit Query] Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(caller_table_links_frame fin t Exit).
exact(admission_set_links bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body).
Qed.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a).


Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Theorem admission_optional_links (s t:state 64 F) addr rv :
mapped s ->Lyt s ->scan s ->caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->caller_table_links u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v /\scan v /\caller_table_links v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t /\scan t /\caller_table_links t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\caller_table_links u)
_ _ _ s t addr rv M (conj L(conj C Links)) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(caller_table_links_frame u v Frame W).
- intros u v key Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(admission_transaction_mark u v key Mu Lu W K Covered Mark))).
- intros u v key r Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(admission_record_mark u v key r Mu Lu W K Covered Mark))).
- intros u v r Here (Lu & Cu & W) Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End Qz18a0.

Module Qz18a1.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Theorem reserved_tables_across_journal {F}(s t:state 64 F)bs tx msg fence first hp stop owns log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns log journal_bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
journal_older_frame s t hp log ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span Before After Own BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)log journal_bytes b n Own Seg)as Ext;unfold segment_apart in Ext;lia. }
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
End Qz18a1.

Module Qz18a2.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1757.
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
(forall index,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(Qz9fd.table_address index)) ->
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
End Qz18a2.

Module Qz18a3.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1757.
Import Qz18a2.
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



Import Qz155a Qz3a4 Qzdfd Qz155b Qz67b Qzd77 Qzd6b Qz1551 Qzd62 Qz155e ProtectedGlobal Qz2f5 Qz2a5 Qz162 Qz4b Qz1 Qz46 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1553 Qzf0b Qz1552 Qz155f.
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
End Qz18a3.

Module Qz18a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzde9 Qz1793 Qz18a3 Qzf0b Qz1757 Qz1552 Qz13e7 Qz17 Qz5 Qz3 Qzed0 Qz155e Qz155c Qzd8e Qze5 Qz46 Qz2b2 Qz67b.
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
End Qz18a4.

Module Qz18a5.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qz151b Qz14f2 Qz14be Qz14d5 Qz14e8 Qz14e7 Qzd62.
Import Qz14e9 Qzdd9 Qzd57.
Theorem catalog_directory_journal_frame {F}(s t:state 64 F)hp top directory segments records zones floor log:
mapped s ->catalog_directory s hp directory segments records zones ->
catalog_address_floor directory records zones floor ->w2n log+journal_bytes<=floor ->
heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
journal_older_frame s t hp log ->catalog_directory t top directory segments records zones.
Proof.
intros M Dir Floor Journal Ptr Grow Dom Byte Key Frame.
refine(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Dom Byte Ptr Grow (or_introl eq_refl) Key _).
pose proof Dir as(_ & _ & _ & _ & _ & Cat).
intros b len Piece a Cell.
pose proof(catalog_read_piece_floor s hp directory segments records zones floor Cat Floor b len Piece)as Above.
pose proof(directory_piece_bounds s hp directory segments records zones Dir b len Piece)as(_ & _ & End).
unfold contained_word in Cell;apply Frame;lia.
Qed.
End Qz18a5.

Module Qz18a6.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qz175d Qz17e Qz1753 Qzdf9 Qzdfe Qz99a Qz1752.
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
End Qz18a6.

Module Qz18a7.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1757 Qz1429.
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
End Qz18a7.

Module Qz18a8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzd6b Qz1551 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.


Import Qz18a7 Qz1757 Qz1552 Qzf0b Qz1550 Qz162.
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
End Qz18a8.

Module Qz18a9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzd6b Qz1551 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.


Import Qz18a7 Qz1757 Qz1552 Qzf0b Qz1550 Qz162.
Import Qzdea Qz14e3 Qz18a3 Qzd6c Qz9fd Qz18a8 Qz13e7.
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
End Qz18a9.

Module Qz18aa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzd6b Qz1551 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.


Import Qz18a7 Qz1757 Qz1552 Qzf0b Qz1550 Qz162.
Import Qzdea Qz14e3 Qz18a3 Qzd6c Qz9fd Qz18a8 Qz13e7.
Import Qz175c Qz1759 Qz14d5 Qz18a9.
Lemma registered_scan_tables_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
state_frame t=state_frame s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)].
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
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz18aa.

Module Qz18ab.
Import Base.
Import panSem.
Import Qzdb Qz183 Qzc30 Qzefa Qzd6c Qz9fd Qz6b0 Qz162 Qz889.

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
End Qz18ab.

Module Qz18ac.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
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
End Qz18ac.

Module Qz18ad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1873 Qzd70 Qz161 Qzd6a Qz889 Qz6b0 Qz6b1 Qzd66 Qz183 Qz9fd Qzc2d Qzde9 Qz162 Qz46 Qz6b3 Qzdb Qz1 Qz50.
Open Scope N_scope.
Definition storage_before {F}(s:state 64 F)(tx fence:word64):=exists tab,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot s tx 32 tab /\root_known_empty s tab /\
w2n tx+72<=w2n tab /\w2n tab+88<=w2n fence.
Lemma storage_before_empty {F}(s:state 64 F)tx fence:storage_before s tx fence ->empty_transaction_storage s.
Proof. intros(tab & T & Slot & R & _);exists tx,tab;auto. Qed.

Theorem carried_storage_before {F}(s t:state 64 F)tx fence:
storage_before s tx fence ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(tab & Ts & (Dom & Field) & Root & Below & End) D G Keep.
exists tab;split;[now rewrite G|split;[split;[now rewrite D|]|split;[|auto]]].
- unfold gas_cell in *;rewrite Keep;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia..].
- unfold root_known_empty,gas_cell in *;rewrite Keep;[exact Root|rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia..].
Qed.

Theorem warmed_empty_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence tab:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s fence ->
w2n tx+72<=w2n tab ->storage_root_cells tx tab s ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(h & os & fs & Hp & _ & _ & _ & _ & _ & Ts & _ & Tx & _ & Gr & _) H Low (Slot & Root) D G K.
pose proof(eq_trans(eq_sym Hp)H)as E;injection E as <-.
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(unfold tx_rows,spec;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs spec Tx Member)as(xs & q & ys & Eq & (Dom & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(In:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s h q(table_address q)88(proj1(proj1 Gr q In))ltac:(left;auto))as(_ & Bound).
apply(carried_storage_before s t tx h);[|exact D|exact G|exact K].
exists tab;split;[exact Ts|split;[split;[exact Dom|exact Slot]|split;[exact Root|split;[exact Low|]]]].
now rewrite Addr.
Qed.
End Qz18ad.

Module Qz18ae.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz18ac Qz1553.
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
End Qz18ae.

Module Qz18af.
Import Base.
Import words.
Import panSem.
Import Qz1852 Qz18ae Qzefa Qz9fd Qz889 Qzc30 Qz9f7 Qz6b0 Qz1 Qzdb Qz183 Qzd66 Qz50 Qz162 Qzc2d Qz67b Qz1444.
Open Scope N_scope.

Definition modified_account_spec:=Build_record_table 16 20 24 32.
Definition creation_account_row {F}(s:state 64 F)tx fence:=
exists row,gas_cell s tx 16=Word(table_address row) /\instance_ready s fence row.

Lemma warmed_creation_account_row {F}(s:state 64 F)bs tx fence:
cold_message_rows s bs tx fence ->creation_account_row s tx fence.
Proof.
intros(os & fs & _ & Tx & Ready).
assert(In:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx In)as(pre & row & post & E & (_ & Field) & _).
exists row;split;[exact Field|apply Ready,in_or_app;right;rewrite E;apply in_elt].
Qed.

Lemma creation_account_row_frame {F}(s t:state 64 F)tx fence:
creation_account_row s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
gas_cell t tx 16=gas_cell s tx 16 ->
(forall row,gas_cell s tx 16=Word(table_address row) ->instance_ready s fence row ->
forall b len a,instance_segments row b len ->contained_word b len a ->memory t a=memory s a) ->
creation_account_row t tx fence.
Proof.
intros(row & Field & Ready) D B Slot Keep;exists row;split;[now rewrite Slot|].
pose proof(Keep row Field Ready)as Cells;destruct Ready as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t fence fence _ _ _ (table_lanes row) _ Live (N.le_refl _) W eq_refl D B Cells).
Qed.

Lemma creation_account_destination {F}(s:state 64 F)tx fence dst:
creation_account_row s tx fence ->gas_cell s tx 16=Word dst ->
(forall hp,heap_ptr_at s hp ->w2n fence<=w2n hp) ->
strong_transaction_target s modified_account_spec dst.
Proof.
intros(row & Field & Ready) Slot Floor;right;intros hp item Ptr Addr Reusable.
assert(E:item=row).
{ apply(reusable_address_unique s hp fence item row Reusable);[apply fresh_instance_is_reusable;exact Ready|congruence]. }
subst item;destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s s fence hp _ _ _ (table_lanes row) _ Live (Floor hp Ptr) W eq_refl eq_refl eq_refl).
intros;reflexivity.
Qed.
End Qz18af.

Module Qz18b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.

Import Qz18ac Qz18ad Qz161 Qz1642.
Import pan_commonProps.
Theorem creation_set_keeps_peer {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret peer j kept prior:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
List.nth_error tx_rows j=Some peer ->(if in_block then True else row<>peer) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
gas_cell s tx(record_offset peer)=Word(table_address kept) ->reusable_instance_ready s prior kept ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall b len a,instance_segments kept b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Index Different Slot Field Kept M T K V Run.
destruct(row_binding_member s tx _ fresh peer Tx (List.nth_error_In _ _ Index))as(xs & q & ys & Eq & (_ & Sl) & _ & Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(reusable_address_unique s hp prior q kept (proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\table_address target=dst /\table_stride target=record_stride row).
{ destruct in_block.
- destruct(row_binding_member s bs _ old row Block Member)as(pre & target & post & Eq0 & (_ & Cell) & _ & Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq0;apply in_elt|auto].
- destruct(row_binding_member s tx _ fresh row Tx Member)as(pre & target & post & Eq0 & (_ & Cell) & _ & Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq0;apply in_elt|auto]. }
assert(Distinct:dst<>table_address q).
{ rewrite map_app in ND;apply NoDup_app_remove_r in ND.
destruct in_block.
- destruct(row_binding_member s bs _ old row Block Member)as(pre & target & post & Old & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as ->;rewrite Old,<-app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address target)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;rewrite Eq;apply in_elt.
- destruct(List.In_nth_error _ _ Member)as(i & I).

destruct(bound_row_nth _ _ _ i row Tx I)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ j peer Tx Index)as(v & Vv & (_ & Sv) & _).
rewrite Slot in Su;rewrite Field in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in ND;apply NoDup_app_remove_l in ND;intro Same.
assert(E:i=j).
{ apply(proj1(List.NoDup_nth_error _)ND i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,Vv;cbn;congruence. }
subst i;rewrite Index in I;injection I as <-;apply Different;reflexivity. }
destruct Selected as(target & It & <- & Size).
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.

intros b len a Seg Cell.
destruct Rq as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L & Len & Hi).
exact(reusable_set_segment s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi
(proj1(apart_as_segments _ _)(proj2 Gr target q It Iq Distinct) _ _ Seg) Cell).
Qed.

Import Qz18af Qz1444 Qz14f4.
Theorem creation_set_keeps_account {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else row<>modified_account_spec) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx fence ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx fence.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx fence Seed D B Field);intros item Cell Ready.
exact(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item fence R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s fence item Ready) M T K V Run).
Qed.

Theorem carried_creation_account {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->creation_account_row s tx fence ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
creation_account_row t tx fence.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Own Seed D B Keep.
apply(creation_account_row_frame s t tx fence Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h fence q r Rq (fresh_instance_is_reusable s fence r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s fence r b len Ready Seg)as(L & H).
unfold segment_apart in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.
End Qz18b0.

Module Qz18b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.

Import Qz18ac Qz18ad Qz161 Qz1642.
Import pan_commonProps.
Import Qz18af Qz18b0 Qz1852 Qzd77 Qzde9.
Definition creation_cold_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\creation_account_row s tx fence.

Lemma creation_cold_older {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
creation_cold_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
creation_cold_rows t tx fence.
Proof.
intros R Own (S & A) D B G Keep;split.
- pose proof R as(h & os & fs & ws & _ & _ & _ & H & _).
apply(carried_storage_before s t tx fence S D G);intros;apply Keep;lia.
- exact(carried_creation_account s t bs tx msg fence first owns R Own A D B Keep).
Qed.

Lemma creation_cold_at_route {F}(site route:state 64 F)ls tx msg bs fence first packet stop owns:
storage_before site tx fence ->cold_message_rows site bs tx fence ->
message_tables_owning site bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
creation_cold_rows route tx fence.
Proof.
intros S Cold Own Prefix Frame Room;pose proof Own as(h & os & fs & ws & _ & _ & _ & _ & _ & MF & _).
destruct Frame as[H T A Span BG TG Dom Byte Keep].
refine(creation_cold_older site route bs tx msg fence first owns
(seed_owned_runtime_tables site bs tx msg fence first owns Own) Prefix
(conj S(warmed_creation_account_row site bs tx fence Cold)) Dom Byte TG _).
intros a L Bound;apply Keep;lia.
Qed.

Lemma creation_cold_heap {F}(s t:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->creation_cold_rows s tx fence ->
table_heap_frame s t h top ->creation_cold_rows t tx fence.
Proof.
intros(h0 & os & fs & ws & Ptr & _ & _ & _ & TxFit & MF & FF & FH & _) (Storage & Account)
[H T A Span BG TG Dom Byte Keep].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- apply(carried_storage_before s t tx fence Storage Dom TG);intros;apply Keep;lia.
- apply(creation_account_row_frame s t tx fence Account Dom Byte).
+ unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
+ intros row Field Ready b len a Seg [Lo Hi];apply Keep;destruct(instance_span s fence row b len Ready Seg);lia.
Qed.
End Qz18b1.

Module Qz18b2.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1758 Qz11fa.
Import Qzd78.
Import Qz174e Qz14bf Qz14e6 Qz14b8 Qz1429 Qz1550 Qz1750.
Import Qz67d Qz186 Qz1428 Qz63c Qz14bd Qz655 Qz67e.
Lemma index_with_later_region {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop) b len:
(forall p n,directory_table_piece s hp tab size stride parts p n ->w2n p+n<=w2n b) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (protect_early_region parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (protect_early_region parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo & Nodes & Order) & Keys & Rel & _);unfold table_outside_segment;repeat split;right;lia. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto))) Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _ (proj1(proj1 Ready)) End ltac:(lia)(proj2(proj2(proj1 Ready) 80(n2w(2*half))ltac:(auto))) Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x (or_introl Q) Cell).
Qed.

Theorem protect_catalog_later_region {F}(s:state 64 F)hp tab parts records zones fence bytes:
catalog_directory s hp tab parts records zones ->
(forall p n,directory_read_piece s hp tab parts records zones p n ->w2n p+n<=w2n fence) ->
(forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->
88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->
let more:=protect_early_region parts fence bytes in
catalog_directory s hp tab more records zones /\catalog_protected_region more records zones fence bytes.
Proof.
intros(H & Name & Base & Bounds & Index & Lists) Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+ intros q n [Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+ split;[exact(index_with_later_region s hp tab 20 24 parts records fence bytes (fun p n P=>Reads p n(or_introl P)) Index)|].
refine(catalog_frame s s hp hp parts more records zones Lists (N.le_refl _) _ (fun q n Q=>or_introl Q) _).
* intros q n Q;exact(proj2(proj2(Bounds q n Q))).
* intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+ intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+ intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End Qz18b2.

Module Qz18b3.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1758 Qz11fa.
Import Qzd78.
Import Qz18b2 Qz843 Qz1759 Qz175c Qz186 Qz9fa Qz14f3 Qzc30 Qz14ef Qz1751 Qz1750 Qz174e.
Lemma protected_inside_region parts records zones p n q size:
catalog_protected_region parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->
catalog_protected_region parts records zones q size.
Proof.
intros((b & cap & Known & Lower & Upper) & Recs & Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold segment_apart in *;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold segment_apart in *;lia.
Qed.
Lemma reusable_table_start {F}(s:state 64 F)hp r b n:
reusable_instance_ready s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
destruct Layout as((Lo & Nodes & Ord) & Keys & Rel & _);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma warm_header_after_message {F}(s:state 64 F)msg warm:
List.Forall2(represents_block_row s msg)message_access_rows warm ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
forall r,List.In r warm ->w2n msg+176<=w2n(table_address r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(gas_cell s msg 152=Word(table_address r))in R;change(gas_cell s msg 160=Word(table_address q))in Q.
unfold load_table in A,B;unfold gas_cell in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x [<-|[<-|[]]];lia.
Qed.
Theorem warm_catalog_from_later_region {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
catalog_protected_region parts records zones fence (w2n hp-w2n fence) ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
catalog_warm_rows s hp parts records zones msg.
Proof.
intros(h & os & fs & ws & H & Al & High & Bs & Tx & Low & M & End & Bg & Tg & Rows & Tr & Warm & Gr & _) Ptr Slab A B.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(protected_inside_region _ _ _ _ _ _ _ Slab).
- pose proof(warm_header_after_message s msg ws Warm A B r I);pose proof(reusable_table_start s hp r p n Ready Seg);lia.
- destruct Ready as(Base & Width & Wide & Live);pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End Qz18b3.

Module Qz18b4.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz162 Qz9fd Qz843 Qz1552 Qzf0b Qz18b3 Qz1550 Qz13e7 Qzc2d Qzc30 Qz67b Qzd6b Qzd6c Qz39b Qzefa Qz186 Qz4b Qz1 Qz6af Qzd66 Qz183.
Open Scope N_scope.
Definition index_message_separation {F}(s:state 64 F)msg:Prop:=
forall hp index,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->forall b len,instance_segments index b len ->
segment_apart b len msg 176 /\forall warm r p k,List.Forall2(represents_block_row s msg)message_access_rows warm ->
List.In r warm ->reusable_instance_ready s hp r ->instance_segments r p k ->segment_apart b len p k.
Theorem early_index_message_separation {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
index_message_separation s msg.
Proof.
intros(h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & Fence & _) A B hp index Ptr Nm Ri b len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(warm_header_after_message s msg warm Warm A B r In).
pose proof(reusable_table_start s _ r p k R Piece);lia.
Qed.
End Qz18b4.

Module Qz18b5.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz162 Qz9fd Qz843 Qz1552 Qzf0b Qz18b3 Qz1550 Qz13e7 Qzc2d Qzc30 Qz67b Qzd6b Qzd6c Qz39b Qzefa Qz186 Qz4b Qz1 Qz6af Qzd66 Qz183.
Open Scope N_scope.
Import Qz18b4 Qz1494 Qz1444 Qz9fd Qzefa.
Lemma bound_warm_member {F}(s:state 64 F)msg hp h warm other r:
List.Forall2(represents_block_row s msg)message_access_rows warm ->
List.Forall2(represents_block_row s msg)message_access_rows other ->
(forall q,List.In q warm ->reusable_instance_ready s hp q) ->
List.In r other ->reusable_instance_ready s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map table_address other r I)as Item.
rewrite <-(bound_row_addresses s msg _ _ T),(bound_row_addresses s msg _ _ B) in Item.
apply in_map_iff in Item as(q & Eq & J).
assert(q=r)by(exact(reusable_address_unique s hp h q r (R q J) Live Eq));now subst.
Qed.
Theorem index_message_separation_from_rows {F}(s:state 64 F)msg hp index warm:
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->
(forall b k,instance_segments index b k ->segment_apart b k msg 176 /\
forall r p n,List.In r warm ->instance_segments r p n ->segment_apart b k p n) ->
index_message_separation s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(reusable_address_unique s h hp ix index (fresh_instance_is_reusable s h ix I)(fresh_instance_is_reusable s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M & W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(bound_warm_member s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qz18b5.

Module Qz18b6.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz162 Qz9fd Qz843 Qz1552 Qzf0b Qz18b3 Qz1550 Qz13e7 Qzc2d Qzc30 Qz67b Qzd6b Qzd6c Qz39b Qzefa Qz186 Qz4b Qz1 Qz6af Qzd66 Qz183.
Open Scope N_scope.
Import Qz18b4 Qz1494 Qz1444 Qz9fd Qzefa.
Import Qz18b5 Qz9f7 Qz39b Qzdea Qz66d.
Lemma relocated_index_segment {F}(s:state 64 F)(hp:word 64)top r q b k:
instance_ready s top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
instance_segments q b k ->instance_segments r b k \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live) Addr [->|Low] Seg;[left;exact Seg|].
destruct Live as(Min & Ak & An & Ao & End & Shape).
assert(L:exists pos,insertion_table_layout s(table_address q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem index_separation_after_relocation {F}(s t:state 64 F)msg hp top old index warm:
index_message_separation s msg ->heap_ptr_at s hp ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address old)) ->instance_ready s hp old ->
FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready t top index ->
table_address index=table_address old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->List.Forall2(represents_block_row t msg)message_access_rows warm ->
(forall r,List.In r warm ->reusable_instance_ready s hp r) ->(forall r,List.In r warm ->reusable_instance_ready t top r) ->
index_message_separation t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(index_message_separation_from_rows t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(relocated_index_segment t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M & Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I (Ready r I) S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L & W & Wide & Live);destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End Qz18b6.

Module Qz18b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qzdea Qzf0b Qz175c Qz18b4 Qz18b6 Qz9fd Qz67b Qzde9 Qz162 Qzc2d Qzc30 Qz1759 Qz14be Qz14f3 Qz14e7 Qz14e8 Qz1758 Qzd78 Qz2ff Qz46 Qz17 Qz1d Qz1 Qzd6c Qzd66 Qz183 Qz4b Qz9f7 Qz1553 Qz14f1 Qz13e7 Qzdb Qzefa Qzd6b Qz6b3 Qzd63 Qz889 Qzd60 Qz6b5 Qz6b0 Qz6af Qz39b Qz1550 Qz14e9.
Open Scope N_scope.

Theorem registered_scan_message_field {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation s msg ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg.
Proof.
intros OffBound NotAA NotAK M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) Is Region H Stop Al Span G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
destruct Tables as(h & os0 & fs0 & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,segment_apart b k msg 176 ->contained_word b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S [L U] E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold segment_apart;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:reusable_instance_group t top owns((old++fresh)++ws0)).
{ apply(runtime_group_data_frame s t hp top _ _ Gr (proj1 Span) Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a C;destruct(directory_piece_bounds s hp dir parts records zones Dir b k Piece)as(_ & _ & End).
destruct(proj1 Heat)as(Cover & Rows & Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(catalog_pieces_apart s hp dir parts records zones msg 176
(proj2(proj2(proj2(proj2(proj2 Dir))))) Cover Rows Zones b k Piece)]. }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(instance_span s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a (proj1(Is hp index H Name Ready b k S)) C)]. }
assert(IName:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(index_separation_after_relocation s t msg hp top index index ws0 Is H ltac:(lia) Name Ready IName Ix eq_refl (or_introl eq_refl)
Warm Wt (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _ (or_intror I))))) ].
assert(HeatT:catalog_warm_rows t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _ (or_intror I))))|].
exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Field & Slot)];[now left|right;exists i;split;[exact Field|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Before.
unfold contained_word;assert(i+8<=72)by(cbn in Field;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.

Theorem registered_scan_handler_field {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation s msg ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg.
Proof.
apply(registered_scan_message_field s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.


Lemma registered_scan_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owns fence(w2n first-w2n fence) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation s msg ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg.
Proof.
intros M Mem G Dom Byte Owned (Scan & Ix).
pose proof(proj1 Scan)as(hp & old & fresh & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
exact(registered_scan_handler_field s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
M Scan Ix Owned Ptr Top Al (conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qz18b7.

Module Qz18b8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qzd95 Qz2c8 Qz248 Qz630.
Import Qz1740 Qz184e.
Section Stages.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Local Abbreviation tables:=(ordinary_fresh_tables bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\block_receipt_rows s bs bo arr).










End Stages.
End Qz18b8.

Module Qz18b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import Qz6b7.
Import Qz1597 Qz1598 Qz156d.
Theorem system_catalog_after_return {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:
system_builder_geometry en bs tx arr buf floor ->
journal_output_state en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
output_fields t bo(w2n arr+128)[(56,arr);(64,idx)] ->
block_payload_words t pl rows n bs ->
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros [Buf Order KeyEnd Base Align High Floor]
(h & key & l & owner & old & H & K & L & Cap & Low & Before & End & Gap & Out & Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as <-;rewrite J in L;injection L as <-.
destruct Read as(B & _ & Sponge & _ & _ & Apart & _);rewrite Bs in B;injection B as <-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(scan_recovers_prior_withdrawal_catalog t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp & os & fs & Hp & _).
destruct(active_group_journal_read_layout t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab & R).
exists idx,hp,(block_key_address bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Qz18b9.

Module Qz18ba.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import Qz6b7.
Import Qz1597 Qz1598 Qz156d.
Import Qz18b9 Qz13e5 Qz99a Qzced Qz2f5.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_catalog_key_scope k:=if bool_decide(k=strlit "bal_key_buf")then after_builder_name else after_init_name.
Example system_catalog_key_checks:
forallb(fun k=>forallb(Qz2f5.entry_ok k(system_catalog_key_scope k))(functions guestAst) &&
keeps_key k(system_catalog_key_scope k)body)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem system_return_catalog_keys {F}(en t:state 64 F)rv:
code en=guest_table ->evaluate(body,en)=(Some(panSem.Return rv),t) ->
forall k,List.In k [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(run_keeps_key _ _ Closed (body,en) C Good _ _ Run).
Qed.
End Qz18ba.

Module Qz18bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz112e Qz1306 Qz12ec Qzea6.
Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14e9 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qz14be Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda.
Import Qz183 Qz436 Qz9f7 Qz39b Qz9f2 Qz6b5 Qzd24 Qzd57 Qzd54 Qzdb Qz46 Qzdfe.
Import Qz6b7.
Import Qz1597 Qz1598 Qz156d.
Import Qzcef Qzfd7 Qz99a Qz7e Qz50 Qz5f5 Qz40a Qz162 Qz1c8.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1599 Qzf0b.
Import Qzd6b Qzd68.
Import Qz184e Qz1822 Qzd6c Qz15ba Qz1552 Qz1757 Qz1550 Qz15bb Qzd55 Qz17e3 Qz18ba Qz3a5 Qz173e.

Lemma runtime_receipt_rows {F}(s:state 64 F)bs tx msg fence first bo arr owns:
runtime_tables_owning s bs tx msg fence first owns ->owns bo(receipt_region_size bo arr) ->
block_receipt_rows s bs bo arr.
Proof.
intros(h & old & fresh & warm & H & A & Max & BL & TL & Fence & MH & End & Bs & Ts & Bind & Tr & W & Group & _) Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))
by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(bound_reusable_rows_unique s hp h bs _ xs old B Bind
(fun r I=>fresh_instance_is_reusable s hp r (Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I)) bo _ b len Own S).
Qed.

Lemma runtime_table_restriction {F}(s:state 64 F)bs tx msg fence first (owns small:word 64->N->Prop):
(forall b len,small b len ->owns b len) ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first small.
Proof.
intros Sub (hp & old & fresh & warm & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R & Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.

Lemma registered_catalog_at_heap {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:
heap_ptr_at s hp ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top & parts & records & zones & old & fresh & index & T & D & B & Tr & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Fl & Bound & Regions & _).
unfold heap_ptr_at in H,T;rewrite H in T;injection T as <-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(catalog_reads_before_frontier s hp dir parts records zones _ D (N.le_refl _)).
Qed.

Definition wrapper_keys:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(system_catalog_key_scope k)message_wrapper)wrapper_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem registered_wrapper_layout {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:
mapped s ->evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)s ->
system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns bo(receipt_region_size bo arr) ->
runtime_tables_owning t bs tx msg fence first(add_interval owns packet stop) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) ->
(forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)t /\block_receipt_rows t bs bo arr.
Proof.
intros M Run (Out & All) Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload & (idx & Journal) & _).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp & old & fresh & warm & H & A & Max & BsEnd & TxEnd & Fence & Msg & Top & Bt & _).
assert(Names:forall k,List.In k wrapper_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _)) system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed & _).
exact(run_keeps_key _ _ Closed (message_wrapper,s) (proj1 M)
((proj1(forallb_forall _ _)) wrapper_key_checks k I) _ _ Run). }
assert(Pay:block_payload_words t pl rows n bs).
{ destruct Payload as(_ & P & PE & R & RE & Row & Count);split;[exact Bt|].
repeat split;try assumption;unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto);assumption. }
assert(Fields:output_fields t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & Bound & _ & Fields) & _).
split;[rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (message_wrapper,s)(proj1 M) eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & Dom & Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold gas_cell;rewrite Keep;[exact Read|]. unfold system_early_catalog_cells;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(runtime_tables_with_packet t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction t bs tx msg fence first _ _ (fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end) Tables))as Gr.
pose proof(reusable_system_catalog_after_return s t bs pl rows n bo arr tx log buf ws dir floor idx idx (w2n hp) msg fence first
Geo Journal Sk Bs J Names Fields Pay Gr (registered_catalog_at_heap t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(runtime_receipt_rows t bs tx msg fence first bo arr _ Tables (or_introl Gap))].
apply(catalog_request_output_value t bo arr pl rows n bs ws _ Cat).
unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto).
exact(request_output_count_value s bo arr _ Out).
Qed.
End Qz18bb.

Module Qz18bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzd6b Qz1551 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.


Import Qz18a7 Qz1757 Qz1552 Qzf0b Qz1550 Qz162.
Import Qz18a3 Qz18a9 Qz18a8 Qz1a3.
Theorem ordinary_wrapper_registered_return {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=add_interval owns packet stop in
let Inv:=fun u=>runtime_tables_owning u bs tx msg fence first more /\
runtime_registered_packet u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) in
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\table_heap_frame s en packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en /\
(Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room & Layout & Span96 & Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(wrapper_prefix_registered s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(registered_message_frame mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr & Cat).
destruct(wrapper_results_keep_registered_packet post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell dir floor msg fence first more (w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result) as(G & C & Words).
split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qz18bc.

Module Qz18bd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3a5 Qzd88 Qzd87 Qz3a4 Qz4d6 Qz4b8 Qz4d5 Qzdcf Qz1000 Qz1558 Qz9d3 Qz4d2 Qz4be Qz191 Qz2a0 Qzca Qz1a2 Qz1c8 Qz162 Qzde9 Qz13e7 Qzd95 Qz9ff Qz2a3 Qz131 Qz6d3 Qzdb Qz797 Qz1 Qz2ff Qz46 Qz5f Qz4b Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz18a8 Qz18a9 Qzf0b Qz1757 Qzd77 Qz1551 Qzd68.

Theorem wrapper_registered_route {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached message_wrapper s route_site route /\evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word route(strlit "msg")msg /\gas_cell route msg 24=Word ptr /\
has_word route(strlit "out")packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
table_heap_frame s route packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\runtime_tables_owning route bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E)).
injection Ret as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H).
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(reached_domain _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(wrapper_prefix_registered s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End Qz18bd.

Module Qz18be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz1d Qz19d Qz1a3 Qz50 Qz1 Qz3a5 Qz249 Qz1740 Qz18b8 Qz18bb Qz18bc Qzd6b Qzf0b Qzd77 Qzd68 Qz4b8 Qz4d6 Qzd62 Qz156d Qz1551 Qz1757 Qz1552 Qz1599 Qzd5c Qzd63 Qzd54 Qzd64 Qz39b Qzde9 Qz162 Qz7e Qz9ec Qzd57 Qzdb Qz184e Qz173e Qzcef Qz2a3 Qz14f7.
Import Qz1822 Qz46 Qz6b7 Qz9ff Qz22 Qz19b.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz18bd Qz18a9.
Import Qz67b Qz13e7.
Open Scope N_scope.

Definition wrapper_saved_word pl bo a:=system_early_catalog_cells pl bo a \/contained_word bo 72 a.

Section Wrapper.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).

Definition wrapper_entry_layout (s:state 64 F) msg ptr tx log buf dir floor fence first :=
has_word s(strlit "msg")msg /\allocated_region s msg /\gas_cell s msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
system_builder_geometry s bs tx arr buf floor /\
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
message_tables_owning s bs tx msg fence first(regions tx log buf fence first) /\
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Definition wrapper_packet_origin p (en:state 64 F) msg packet:=
exists site ls ret,let entry:=set_locals ls(dec_clock site)in
reached Qz1d.entry_call start invoke_message site /\
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret /\
has_word entry(strlit "msg")msg /\heap_ptr_at entry packet /\reached message_wrapper entry p en.







Definition registered_process_returns_at_for (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin process_body en msg packet ->reached Qz1d.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid /\forall a,watch a ->memory mid a=memory en a.




Definition registered_creation_returns_at_for (entry:state 64 F) msg tx log buf dir floor fence first (regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin route_site route msg packet ->reached Qz1d.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->registered last /\forall a,watch a ->memory last a=memory route a.




Theorem registered_wrapper_execution (site:state 64 F) ls ret msg ptr packet tx log buf dir floor fence first (owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached Qz1d.entry_call start invoke_message site ->
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->heap_ptr_at s packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->registered_process_returns_at_for s msg tx log buf dir floor fence first owns watch) ->
registered_creation_returns_at_for s msg tx log buf dir floor fence first owns watch ->
exists stop,runtime_tables_owning ret bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached Qz1d.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached message_wrapper s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(wrapper_registered_route s ret msg (n2w 0) packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Layout & Keys & Init).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop (Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)
End ltac:(lia) Msg Target Out Room Span Before Layout Keys To Init)as(Last & Keep).
destruct(registered_message_frame last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr & Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(state_frame ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(ordinary_wrapper_registered_return s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en & mid & frame & stop & To & Body & Msg & Room & Span & Layout & Keys & Init & Finish).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To) Body ltac:(lia) Msg Room Span Layout Keys Init)as(End & Keep).
destruct(Finish End)as((Returned & Scan) & Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.












End Wrapper.
End Qz18be.

Module Qz18bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.




Import Qz18b7 Qz175c Qz18b4 Qzf0b Qz162 Qz12c7 Qz18be Qz1599 Qz67b.
End Qz18bf.

Module Qz18c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Theorem mapped_invariant_check {F} root(start:state 64 F) (P:state 64 F->Prop) leaf allow p:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->preserves_phrase root start P q) ->
(forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args) ->
invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun s:state 64 F=>exists u,mapped u /\P u /\memory_globals s=memory_globals u /\memaddrs s=memaddrs u /\be s=be u).
assert(Get:forall s,Live s ->P s)by(intros s(u & Mu & Pu & E & D & B);exact(Move u s Mu E D B Pu)).
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:preserves_phrase root start Live p).
{ refine(framed_invariant_check root start Live _ leaf _ allow _ M p Check).
- intros x y E D B (u & Mu & Pu & H & A & O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros q Ok x r y At L Run Flow;apply(Pack y (mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M At))).
exact(Leaves q Ok x r y At (Get x L) Run Flow).
- intros site f args Ok Here x body ls rt r y At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack y (mapped_preserved _ _ _ _ Run (Mx:mapped(set_locals ls(dec_clock x))))).
exact(Calls site f args Ok Here x body ls rt r y At (Get x L) Enter Run Flow). }
intros x r y At Px Run Flow;apply Get;exact(Plan x r y At (Pack x (path_mapped _ _ _ _ M At) Px) Run Flow).
Qed.
End Qz18c0.

Module Qz18c1.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz68 Qz65 Qzc39 Qz123d Qz3e.

Definition top_call(a1 a2:exp 64):prog 64:=panLang.Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")[a1;a2].
Definition decode_dispatch g1 rest1 g2 er ea:prog 64:=
If g1(Seq(top_call(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))rest1)
(If g2(top_call(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea)).
Example after_tx_alloc_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 e2 sh3 e3 g1 rest1 g2 er ea st3a st3b eg ega,after_tx_alloc=
Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1
(Dec(strlit "t")sh2 e2(Dec(strlit "nfields")sh3 e3
(Seq(decode_dispatch g1 rest1 g2 er ea)
(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)slices_binding))))))))
/\Qz3e.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true /\Qz3e.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true
/\Qz3e.framed(strlit "top")rest1=true
/\arena_check decoder_arenas(panLang.Call mr(strlit "memzero")ma)=true /\arena_check decoder_arenas(decode_dispatch g1 rest1 g2 er ea)=true
/\call_global_check heap_key(enabled decoder_heap_readers)(panLang.Call mr(strlit "memzero")ma)=true
/\call_global_check heap_key(enabled decoder_heap_readers)(decode_dispatch g1 rest1 g2 er ea)=true.
Proof. do 21 eexists;split;[reflexivity|vm_compute;repeat split]. Qed.
Example rlp_decoder_shape:exists er ea sh e,rlp_decoder=
Seq(If(Cmp asm.Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))(Raise er ea)panLang.Skip)(Dec(strlit "b0")sh e transaction_alloc).
Proof. do 4 eexists;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_dec {F}mk target(u:state 64 F)k sh e b s:caller_path mk target u(Dec k sh e b)s ->mk(Dec k sh e b)=false ->
exists v,eval s e=Some v /\caller_path mk target u b(set_var k v s).
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_at {F}mk target(u s:state 64 F):caller_path mk target u target s ->mk target=true ->u=s.
Proof. intros P Mk;inversion P;subst;congruence. Qed.

Lemma top_call_slice {F}(s t:state 64 F) a1 a2 st rm:
mapped s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->evaluate(top_call a1 a2,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "top")=Some v /\full_slice st rm v.
Proof.
intros M E1 E2 E;destruct(acall_none _ _ _ _ _ E)as(b & ls & rt & v & z & (vs & A & L & _) & Run & ->).
cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as <-.
rewrite(proj1 M)in L.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(guest_full_slice st rm b ls rt(dec_clock s)z v M L Run)].
Qed.

Lemma dispatch_top {F}(s t:state 64 F) src n g1 rest1 g2 er ea:
mapped s ->has_word s(strlit "p")src ->has_word s(strlit "len")n ->Qz3e.framed(strlit "top")rest1=true ->
evaluate(decode_dispatch g1 rest1 g2 er ea,s)=(None,t) ->
exists st rm v,FLOOKUP(locals t)(strlit "top")=Some v /\full_slice st rm v /\
((st=src+n2w 1 /\rm=n-n2w 1)%w \/(st=src /\rm=n)).
Proof.
intros M Ps Ls Fr E;unfold decode_dispatch in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g1)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- destruct(seq_done _ _ _ _ E)as(u & C & R).
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold has_word in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold has_word in Ls;rewrite Ls;cbn;reflexivity. }
destruct(top_call_slice s u _ _ _ _ M E1 E2 C)as(v & Tv & Fv).
exists(src+n2w 1)%w,(n-n2w 1)%w,v;split;[rewrite(Qz3e.framed_sound _ rest1 Fr _ _ _ R Logic.I);exact Tv|split;[exact Fv|left;split;reflexivity]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g2)as[[[w2]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w2=n2w 0))).
+ destruct(top_call_slice s t(Var Local(strlit "p"))(Var Local(strlit "len"))src n M Ps Ls E)as(v & Tv & Fv).
exists src,n,v;split;[exact Tv|split;[exact Fv|right;split;reflexivity]].
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s ea);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.

Example tx_alloc_keys:prefix_target(binding_name "tx")[strlit "p";strlit "len"]rlp_decoder=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]after_tx_alloc).
Proof. reflexivity. Qed.
Example tx_alloc_heap:call_global_check heap_key(enabled decoder_heap_readers)(before_mark(binding_name "tx")rlp_decoder)=true.
Proof. vm_compute;reflexivity. Qed.
Example slices_marked:binding_name "lst" slices_binding=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma descriptors_widen {F}(s:state 64 F) arr c lo hi lo' hi':
bounded_descriptors s arr c lo hi ->lo'<=lo ->hi<=hi' ->bounded_descriptors s arr c lo' hi'.
Proof. intros D L H j J;destruct(D j J)as(p & m & Dd & A & B & C);exists p,m;split;[exact Dd|lia]. Qed.
Lemma guard_skip {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb(bool_decide (w=n2w 0))).
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
- rewrite (evaluate_eqn panLang.Skip) in E;injection E as <-;reflexivity.
Qed.

(* the transaction field table of a returning decode_transaction_rlp: every descriptor lies inside the decoded input (p,len) *)
End Qz18c1.

Module Qz18c2.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz4b8.
Import Qzb2 Qz71 Qz2c8 Qz29a Qz29c Qz70 Qzca Qz3e.
Import alignment.
Import list.
Import Qzc8f Qz943 Qz196 Qz70 Qz18c1.
Local Opaque evaluate.

Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh && (size_of_shape sh <=? 24)).
Lemma guest_small:forallb(function_good small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma shaped_decl {F} name sh e p (s t:state 64 F):
evaluate(Dec name sh e p,s)=(None,t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(None,u) /\t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body]. destruct (eval s e) as [v|];[|discriminate].
destruct (bool_decide _) eqn:B;[|discriminate]. apply bool_decide_spec in B. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists v,u;auto.
Qed.
Lemma shaped_bind {F} name sh f es p (s t:state 64 F):
evaluate(DecCall name sh f es p,s)=(None,t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool eqn:Ok;[|discriminate]. apply andb_true_iff in Ok as(O1 & _);apply bool_decide_spec in O1.
destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Lemma stores_below (ws:list (word_lab 64)) addr m m':
mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as [|v ws IH];intros addr m E a Above;cbn [mem_stores] in E.
- injection E as <-;reflexivity.
- unfold mem_store in E;destruct (classical_dec (pred_set.IN addr ordinaryDomain)) as [inside|];[|discriminate].
destruct (ordinary_cell _ inside) as [_ room];change (w2n addr+8<=33806089704) in room.
cbn[list.LENGTH]in Above.
assert (Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change (w2n (byte.bytes_in_word:word 64)) with 8;rewrite N.mod_small;[lia|change (w2n addr+8<18446744073709551616);lia]. }
rewrite (IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct (decide _) as [->|];[lia|reflexivity].
Qed.
Lemma store_region {F}(s t:state 64 F) e value addr v:
mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->
globals t=globals s /\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(store_keeps_bindings _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E.
cbn [ValWord] in E;rewrite (proj2 M) in E.
destruct (mem_stores _ _ _ _) as [mem|] eqn:W;[injection E as <-|discriminate];exact (stores_below _ _ _ _ W).
Qed.

Lemma store_value {F}(s t:state 64 F) e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition field_region_step {F}(pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->good_locals small s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->
arena_pointers t hp fp sp /\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.

Lemma field_read {F} p:read_only no_reads p=true ->@field_region_step F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma len_app{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma flat_len_mem(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in *;cbn[List.concat];rewrite len_app.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma narrow_len {F}(s:state 64 F) x(v:panSem.v 64):good_locals small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf & Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma field_store_var {F} off x:off+192<=400 ->narrow x=true ->
@field_region_step F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(store_value _ _ _ _ E)as(v & X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(store_region s t _ (Var Local x)(tx+n2w off)%w v M(increment_eval _ _ _ _ T)X E)as(G & Keep).
pose proof(narrow_len s x v W Nx X)as Len.
split;[unfold arena_pointers;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma field_store_field {F} off x i:off+192<=400 ->narrow x=true ->
@field_region_step F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(store_value _ _ _ _ E)as(c & V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as <-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(narrow_len s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(flat_len_mem vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(store_region s t _ _ (tx+n2w off)%w _ M(increment_eval _ _ _ _ T)V E)as(G & Keep).
split;[unfold arena_pointers;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma field_seq {F} p q:Qz3e.framed tx_key p=true ->decls_good small p=true ->
@field_region_step F p ->@field_region_step F q ->@field_region_step F (Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M W P O T Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(Qz3e.framed_sound _ _ K _ _ _ Part Logic.I);exact T).
pose proof(run_good_locals small guest_small(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Wu Pu O Tu Room End) as (Pt & Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma field_if {F} e p q:@field_region_step F p ->@field_region_step F q ->@field_region_step F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@field_region_step F p ->@field_region_step F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(shaped_decl _ _ _ _ _ _ E) as (v & u & _ & Sh & Run & ->).
assert(Wv:good_locals small(set_var key v s))by(apply(gl_update small _ key v W);rewrite<-Sh;exact Sk).
apply(IH (set_var key v s) u tx hp fp sp M Wv P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact Room|exact Run].
Qed.
Lemma field_framed_call {F} key f args:@frame_call F f ->@field_region_step F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a L1 L2;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Lemma field_bind {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@field_region_step F q ->
@field_region_step F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
assert(Wb:good_locals small bound)by(apply(gl_update small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body) as (Pt & Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Theorem checked_field_region {F}:@field_region_step F(before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first [apply field_read;reflexivity|apply field_store_var;[vm_compute;congruence|reflexivity]|
apply field_store_field;[vm_compute;congruence|reflexivity]|
apply field_seq;[reflexivity|vm_compute;reflexivity| |]|apply field_if|apply field_decl;[discriminate|vm_compute;reflexivity|]|
apply field_framed_call;first [exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]|
apply field_bind;[discriminate|vm_compute;reflexivity|exact(@bytes_item_frame F)|]].
Qed.
End Qz18c2.

Module Qz18c3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qz5e6 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1a2 Qz2ff Qz1a3 Qz50 Qz63 Qz45f Qz45b Qz945 Qz17bd Qz39b Qz31f Qz4b Qz162 Qz1853 Qz13e7 Qz17f5 Qz17e Qz1b Qz2f5 Qz1 Qz46 Qz191 Qz22.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma dispatch_alloc_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(dispatch_alloc,s)=(r,t) ->launch_flow r ->
exists b ls rt val z last,Qz7e.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in
child_run dispatch_alloc s dispatch_alloc_tail mid /\
evaluate(dispatch_alloc_tail,mid)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M E Flow;unfold dispatch_alloc in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(dispatch_alloc_tail,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma dispatch_copy_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(dispatch_alloc_tail,s)=(r,t) ->launch_flow r ->
exists b ls rt v z mid,Qz7e.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\state_frame mid=state_frame z /\
evaluate(dispatch_copy,s)=(None,mid) /\evaluate(dispatch_copy_rest,mid)=(r,t).
Proof.
intros M E Flow;unfold dispatch_alloc_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(dispatch_copy,s))as[o mid]eqn:C in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold dispatch_copy in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import Qze85 Qza4.
Theorem dispatch_allocated_copy {F}(s t:state 64 F) hp r:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(dispatch_alloc,s)=(r,t) ->launch_flow r ->
exists mid last,reached dispatch_alloc s dispatch_copy_rest mid /\has_word mid(strlit "daddr")hp /\
evaluate(dispatch_copy_rest,mid)=(r,last) /\state_frame t=state_frame last /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\unchanged_around_bytes s mid (w2n hp) 20.
Proof.
intros M H Max Eval Flow.
destruct(dispatch_alloc_flow s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(alloc_call_frame s z _ b ls rt val (proj1 M) En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ (reached_root _ _) Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(dispatch_copy_flow entry last r Me Tail Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs & A & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Look)as ->.
pose proof(memcpy_globals (set_locals loc(dec_clock entry))fin _ (proj1 Me) Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal (@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D & _ & B & _).
assert(Reached:reached dispatch_alloc s dispatch_copy_rest mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:has_word entry(strlit "daddr")hp)by(unfold has_word,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:has_word mid(strlit "daddr")hp)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold heap_ptr_at;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal (@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal (@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(delegation_copy_frame entry mid hp Me Dst ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copied)as(_ & _ & Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qz18c3.

Module Qz18c4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz461 Qz460 Qz51 Qz7e Qz19d Qz31f Qz5 Qz3.
Import Qz465 Qz387.
Import Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz797.
Fixpoint site_invariant_check (leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>site_invariant_check leaf callee a &&site_invariant_check leaf callee b
|While _ b=>ordinary_with_bytes b &&site_invariant_check leaf callee b
|Dec _ _ _ b=>site_invariant_check leaf callee b
|DecCall _ _ f _ b=>callee p f &&site_invariant_check leaf callee b
|Call(Some(dst,None))f _=>local_destination dst &&callee p f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Variables (leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee p f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Theorem site_invariant_check_sound p:site_invariant_check leaf callee p=true ->preserves_phrase root start P p.
Proof.
induction p;cbn [site_invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q) eqn:H;[intro;exact(leaves q H)|] end;try discriminate.
- intro Q;apply preserves_decl;[exact same|auto].
- rewrite andb_true_iff;intros(A & B);apply preserves_seq;auto.
- rewrite andb_true_iff;intros(A & B);apply preserves_if;auto.
- rewrite andb_true_iff;intros(K & B);apply preserves_ordinary_while;[exact same|exact K|auto].
- lazymatch goal with |-context[match ?kind with _=>_ end]=>destruct kind as[[dst [handler|]]|] end;try discriminate.
rewrite andb_true_iff;intros(L & K);apply preserves_plain_call;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q);apply preserves_bound_call;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.

Theorem mapped_site_invariant_check {F} root(start:state 64 F)(P:state 64 F->Prop) leaf allow p:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->preserves_phrase root start P q) ->
(forall site f args,allow site f=true ->calls_here site f args ->preserves_invocation root start P site f args) ->
site_invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun x:state 64 F=>exists u,mapped u /\P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Live x ->Live y).
{ intros x y G (u & Mu & Pu & Du & Bu & Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At (u & Mu & Pu & Du & Bu & Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:preserves_phrase root start Live p).
{ refine(site_invariant_check_sound root start Live Same _ _ _ _ p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E Mx)).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Leaves q Leaf x r t At (Get q x At Prior) E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Calls q f args Test Here x b ls rt r t At (Get q x At Prior) Enter E Flow). }
intros x r t At Px E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Run x r t At (Pack x Mx (reached_byte_order _ _ _ _ At) Px) E Flow)as(u & Mu & Pu & Du & Bu & G).
apply(Move u t Mu G);[rewrite Du,(proj2 M),(proj2(mapped_preserved _ _ _ _ E Mx));reflexivity|
rewrite Bu;exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At))|exact Pu].
Qed.
End Qz18c4.

Module Qz18c5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz972 Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition dispatch_set_call field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(table_arguments field).
Definition matches_dispatch_set field (q:prog 64):bool:=match q with
|panLang.Call(Some(None,None)) f args=>bool_decide(f=strlit "htab_set") &&matches_table field args
|_=>false end.
Definition dispatch_set_site q:=existsb(fun field=>matches_dispatch_set field q)[transaction_reads;block_reads;transaction_code;warm_addresses].
Lemma dispatch_set_site_exact q:dispatch_set_site q=true ->exists field,q=dispatch_set_call field.
Proof.
intros Pass;apply existsb_exists in Pass as(field & _ & P);exists field.
unfold matches_dispatch_set in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn & Args);apply bool_decide_spec in Fn;apply matched_arguments in Args;subst;reflexivity.
Qed.
Lemma dispatch_set_exit {F} tab (s t:state 64 F) r:
code s=guest_table ->evaluate(dispatch_set_call tab,s)=(r,t) ->launch_flow r ->
exists p ls rt rv z,Qz7e.entry_call s(strlit "htab_set")(table_arguments tab)p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_free_sound (dispatch_set_call tab,s) C ltac:(destruct tab;vm_compute;reflexivity) _ _ E v eq_refl). }
destruct(ordinary_call_exit _ _ _ _ _ E Norm)as(vs & p & ls & rt & rv & z & A & L & B & -> & End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(returned_discard_has_clock _ _ _ _ E)]]|auto].
Qed.
End Qz18c5.

Module Qz18c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzde9 Qzdb Qz46.
Open Scope N_scope.

Definition ordinary_recipient_cells {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\
gas_cell s msg 24=Word ptr /\gas_cell s msg 32=Word ptr.

Lemma ordinary_recipient_cells_frame {F}(s t:state 64 F) msg bs hp stop:
ordinary_recipient_cells s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->
ordinary_recipient_cells t msg bs.
Proof.
intros(ptr & Lo & Hi & A & B) Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold gas_cell in *;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz18c6.

Module Qz18c7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e Qz1a3 Qz1 Qz1a2 Qz2f5 ProtectedGlobal Qz2a5 Qz159.
Import Qz431 Qz34b Qz196 Qzd88 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz2f4 Qz4c5 Qz3e Qz4bf Qz46 Qz4d Qzdb Qz468 Qzdd2 Qzd8a.
Definition recipient_call_mark (q:prog 64):=match q with
|DecCall _ _ name [Var Local k] _=>bool_decide(k=strlit "recipient") &&
(bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of"))
|_=>false end.
Definition recipient_reads:=DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load]
(Seq(If live_guard live_arm panLang.Skip)recipient_code_site).
Example recipient_reads_scoped:
forallb(excluded_entry recipient_call_mark dispatch_member)(functions guestAst)=true /\
scoped_slot(strlit "recipient")recipient_call_mark dispatch_member recipient_reads=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem dispatch_recipient_call_key {F}(en u:state 64 F) ev msg bs q f args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->ordinary_recipient_cells en msg bs ->
reached dispatch_body en q u ->calls_here q f args ->recipient_call_mark q=true ->
exists ptr,has_word u(strlit "recipient")ptr /\sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link (ptr & Low & High & Target & Dest) Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(p & t & First & Tail)];[contradiction|].
inversion First;subst;pose proof(frame_slot_read en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _ |- _=>rewrite Read in E;injection E as <- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(Zero:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Target in T;injection T as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0054.Qzdd4.past_skipped_branch _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
destruct(reach_first _ _ _ _ R1)as[(<- & _)|(b & cur & Bind & R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ recipient_load=Some ?x |- _=>
destruct(shaped_one x(eq_sym Sh))as(w & ->);destruct(frame_operand_cell s _ 32 w E)as(m & Word' & Cell)end.
unfold has_word in M,Word';rewrite M in Word';injection Word' as <-.
change(gas_cell en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as <-.
exists ptr;split;[|auto];unfold has_word.
rewrite(scoped_slot_sound(strlit "recipient")recipient_call_mark dispatch_member(proj1 recipient_reads_scoped)
recipient_reads(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s) u q C R2 Mark).
apply bind_same.
Qed.
End Qz18c7.

Module Qz18c8.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz3e Qz2f4.
Local Opaque guest_table evaluate.

Import words.
Import extra.
Import Qzd0f Qz18c5 Qz972 Qz4c6 Qz2f9 Qz1 Qz65c Qz17 Qz1d Qz46c Qz1a2.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=matches_dispatch_set Qz972.transaction_reads q ||matches_dispatch_set block_reads q.
Definition read_helpers:=map strlit ["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition read_helper f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition outside_read f:=(dispatch_member f || deploy_member f) &&negb(read_helper f).
Definition read_arg (args:list(exp 64)):=match args with
|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition read_edge f args:=outside_read f || (read_helper f &&read_arg args).
Fixpoint read_path_check (p:prog 64) :=
match p with
| Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q
| Seq a b=>framed addr a &&read_path_check a &&read_path_check b
| If _ a b=>read_path_check a &&read_path_check b
| While _ b=>framed addr b &&read_path_check b
| DecCall name _ f args q=>negb(bool_decide(name=addr)) &&read_edge f args &&read_path_check q
| Call(Some(_,Some _)) _ _=>false
| Call _ f args=>read_edge f args
|_=>true end.

Example read_helpers_closed:forallb(excluded_entry read_mark outside_read)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition check_read_helper f:=match FLOOKUP guest_table f with
|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p
|_=>false end.
Example read_helpers_checked:forallb check_read_helper read_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma read_helper_lookup f:read_helper f=true ->exists p sh,
FLOOKUP guest_table f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold read_helper in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold check_read_helper in All.
destruct(FLOOKUP guest_table f)as[[params [p sh]]|];try discriminate All.
destruct params as[|[key shape] rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma passed_read_key {F}(x:state 64 F) f body ls rt w key:
code x=guest_table ->has_word x key w ->read_helper f=true ->
Qz7e.entry_call x f [Var Local key] body ls rt ->
read_path_check body=true /\has_word(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs & A & L & Tick).
destruct(read_helper_lookup f Name)as(p & sh & Fn & Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as <-.
rewrite C in L;destruct(unary_entry_value f addr _ body ls rt p sh Fn L)as(v & E & Local & ->).
injection E as <-;exact(conj Check Local).
Qed.
Lemma read_helper_entry {F}(x:state 64 F) f args body ls rt w:
code x=guest_table ->has_word x addr w ->read_helper f=true ->read_arg args=true ->
Qz7e.entry_call x f args body ls rt ->
read_path_check body=true /\has_word(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[read_arg]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(passed_read_key x f body ls rt w addr C Word Name).
Qed.
Lemma read_edge_step {F}(x:state 64 F) f args body ls rt w:
code x=guest_table ->has_word x addr w ->read_edge f args=true ->
Qz7e.entry_call x f args body ls rt ->
excludes_site read_mark outside_read body=true \/(read_path_check body=true /\has_word(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(excluded_body _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(read_helper_entry x f args body ls rt w C Name H A En).
Qed.
Theorem read_key_at_site {F} root(start:state 64 F) w:
code start=guest_table ->read_path_check root=true ->has_word start addr w ->
forall target s,reached root start target s ->read_mark target=true ->has_word s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark outside_read target=true \/
(read_path_check target=true /\has_word s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(path_code _ _ Code _ _ Visit) as C.
destruct IH as[Closed|[Check Bound]];[left;exact(exclusion_step _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn [read_path_check] in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end.
- right;tauto.
- destruct Check as[[Fr _] Q];right;split;[exact Q|]. unfold has_word in *;rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst [handler|]]|];[discriminate Check| |];eapply read_edge_step;eauto.
- eapply read_edge_step;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn [read_path_check];apply andb_true_iff;tauto|].
unfold has_word in *;rewrite(framed_sound _ _ (proj1 Check) _ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end. }
destruct Path as[Closed|[_ Eq]];[pose proof(excluded_reach _ _ read_helpers_closed target s target s (path_code _ _ Code _ _ Reach) Closed (reached_root _ _));congruence|exact Eq].
Qed.

Example deploy_read_path:read_path_check (function_body guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz18c8.

Module Qz18c9.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1 Qz1a2 Qz5e6 Qz18c8 Qz7e Qz19d Qz18c5 Qz972 Qz4c0 Qz2f4 Qz5 Qz3 Qzd68 Qz67e Qzea1 Qz4c6 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition delegated_key_call(q:prog 64):=match q with
|DecCall _ _ name [Var Local k] _=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of")
|_=>false end.
Example delegated_key_call_check:
forallb(excluded_entry delegated_key_call dispatch_member)(functions guestAst)=true /\
scoped_slot(strlit "daddr")delegated_key_call dispatch_member dispatch_copy_rest=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_call_key {F}(copied u:state 64 F) q key:
code copied=guest_table ->has_word copied(strlit "daddr")key ->
reached dispatch_copy_rest copied q u ->delegated_key_call q=true ->has_word u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold has_word.
rewrite(scoped_slot_sound(strlit "daddr")delegated_key_call dispatch_member(proj1 delegated_key_call_check)
dispatch_copy_rest(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.

Theorem delegated_read_query {F}(copied u a:state 64 F) q body ls rt tab key top owns:
code copied=guest_table ->has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->
reached dispatch_copy_rest copied q u ->delegated_key_call q=true ->
Qz7e.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->
reached body (set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=transaction_reads \/tab=block_reads) ->
has_word a(strlit "addr")key /\owned_query 20 (add_interval owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(delegated_call_key copied u q key C D At Mark)as Word.
pose proof(path_code _ _ C _ _ At)as Cu.
destruct(passed_read_key u (strlit "ext_code_of")body ls rt key (strlit "daddr")Cu Word eq_refl En)as(Check & Bind).
split.
- apply(read_key_at_site body (set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top owns Al Fit)].
Qed.
End Qz18c9.

Module Qz18ca.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18b4 Qzf0b Qz18be Qz1599 Qz67b Qz4c6 Qz4c8 Qz4c9 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz1853 Qz13e7 Qz390 Qz2a5 Qz162 Qzc2d Qzc30 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Definition dispatch_scan_leaf p:=pure_statement p || (dispatch_message_write p ||dispatch_frame_write p).
Definition dispatch_scan_name f:=dispatch_mutates f ||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=dispatch_scan_name f &&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf (p:prog 64):=dispatch_alloc_mark p &&bool_decide(p=dispatch_alloc).



Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Definition fee_names_check p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:fee_names_check(function_body guestFn_charge_gas)=true /\fee_names_check(function_body guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma dispatch_fee_names {F}(x z:state 64 F) f args body ls rt r:
code x=guest_table ->fee_entry f=true ->Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key (strlit "heap_ptr"::dispatch_names) ->
FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee (vs & Args & Lookup & Tick) Run key I.
assert(Check:fee_names_check body=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(mapped_body x _ _ _ _ _ _ _ _ C (eq_refl:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold fee_names_check in Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 4) body (Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.

Import Qz18c4 Qz18c7 Qz18c9.
Definition plain_dispatch_read(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition copied_warm_call(q:prog 64):=match q with
|Call _ name [Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr")
|_=>false end.
Definition dispatch_outer_site q f:=negb(dispatch_data_writer f) || bool_decide(f=strlit "compute_jumpdests") ||
recipient_call_mark q ||plain_dispatch_read q.
Definition dispatch_buffer_site q f:=negb(dispatch_data_writer f) ||delegated_key_call q ||copied_warm_call q.
Example dispatch_phase_plans:
site_invariant_check(fun q=>copy_leaf q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&dispatch_outer_site q f)dispatch_body=true /\
site_invariant_check(fun q=>false ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&dispatch_buffer_site q f)dispatch_copy_rest=true.
Proof.
vm_compute;split;try reflexivity.
match goal with |-context[?d (?left = ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.







Import Qza4 Qz18bb Qzd68.
End Qz18ca.

Module Qz18cb.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz18a4 Qz1757.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
(runtime_tables_owning s bs tx msg fence first owns /\
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s h parts records zones msg
else catalog_protected_region parts records zones packet bytes)).

Theorem registered_interval_by_mode (warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (bytes:N) msg fence first hp top lo (owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Extra & IX) H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg [L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a [L U];pose proof(catalog_read_piece_floor s hp dir parts records zones floor (proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b k Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b k Piece)as(_ & _ & End);apply Keep;lia. }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a S [L U];pose proof(instance_span s hp index b k Ready S).
destruct Ready as(Base & W & Wide & Live);pose proof(table_contents_segments s hp _ _ _ _ Live Base Wide b k S)as(_ & _ & End);apply Keep;lia. }
assert(ExtraT:(if warm then catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg
else catalog_protected_region parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet & Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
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

Qed.





Theorem registered_heap_owned_interval {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (bytes:N) msg fence first hp top lo (owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply (registered_interval_by_mode false). Qed.
End Qz18cb.

Module Qz18cc.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18b6 Qz18b5 Qzd78.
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
End Qz18cc.

Module Qz18cd.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18b6 Qz18b5 Qzd78.
Import Qz18cc Qzdfe Qzdf9.
Theorem storage_key_index_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=block_key_address bs in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->index_message_separation t msg.
Proof.
intros owns key ((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Stable (Before & After) Early Names Dom Byte W.
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(index_separation_memory_frame s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _) Name ltac:(now rewrite Names) Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a [L E];apply W;right;lia.
- intros b k a Seg [L E];pose proof(instance_span s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg [L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _ (or_intror I))) key 64 b k Own Seg);[right|left];lia.
Qed.
End Qz18cd.

Module Qz18ce.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz18b6 Qz18b5 Qzd78.
Import Qz18cc.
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
End Qz18ce.

Module Qz18cf.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18b4 Qz18ce.
Theorem account_witness_index_separation input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
End Qz18cf.

Module Qz18d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz9b7 Qz634 Qz4ce Qz5db Qz5d9 Qz5f9.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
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
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.

Import Qz43b.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import Qz2f5 Qz319.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import Qz5e2 Qz6c5 Qz46a.
Import Qz6ca Qz6a3 Qz6a2 Qz3fa Qz3fc Qz39b Qz7 Qz484 Qz481 Qz482 Qz45b.
Import list.
Import extra.
Import Qz6cb Qzd0e Qz1a2 Qzdb.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz1d Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Import Qz4b Qzd10 Qz2f0 Qz975 Qz60f Qz5f2 Qz977 Qz97e Qz63b Qz6c5.
Import Qz6de Qzd13 Qz5e9 Qz461 Qz6cc Qz4d6 Qz2a3 Qz22 Qzd14 Qz4c6 Qz5f Qz46 Qz162 Qz437.
Import SourceSemantics.
Import Qz6ba Qz322 Qz5f Qz45b Qz1a3 Qz4c9 Qz6cf Qz484.


Import Qz634 Qz5f9 Qz62f Qz63b.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz46.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz974.
Import Qz4d2 Qz4be Qz9b6 Qz889.
Import Qz4b3 Qz52 Qz464 Qz6cc Qz2b7 Qz466 Qz461 Qz31f Qz19d Qz51 Qz2b8 Qz4c1.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import Qz1a2 Qzdb Qz5da Qz6b7 Qz2a3 Qzd0c Qzafd Qz9e2 Qz99a Qz9e3 Qzaea Qz6c0 Qz2ff Qz5e9 Qz6b8 Qz4d1.
Import Qz60f.

Import Qz9b7 Qz9c3 Qz9b8 Qz2f5.
Import Base.
Import Qzea5 Qz12ff Qz12f9 Qzc31 Qz9ae Qz9e3 Qz9b7 Qzc77 Qz31c Qz60f Qz40a Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz436 Qz891 Qzc61 Qzea7.
Import Qz6ca.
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
allocmark bind=true ->(forallb(excluded_entry allocmark Qz5da.writer_family)(functions guestAst)=true) ->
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
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root_read en ->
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
code start=guest_table ->reached Qz1d.entry_call start root_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->reached root_read wrapper p s ->
calls_here p(strlit "decode_account_from_leaf")args ->
Qz7e.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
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
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start root_read wrapper ->heap_ptr_at wrapper base ->w2n base<=w2n heap_limit ->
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
reached Qz1d.entry_call start root_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
Qz7e.entry_call st f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock st))a).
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
Qz7e.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)nibble_key=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here (vs & A & L & Tick) Buf Floor;pose proof(witness_key_args_sr en s site args C At Here)as ->.
change(FLOOKUP(globals s)nibble_buffer=Some(ValWord buf))in Buf.
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qz2f5.entry_ok nibble_key ws_member_sr)(functions guestAst)=true /\keeps_key nibble_key ws_member_sr root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Theorem initialized_witness_word_sr input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start root_read en ->heap_ptr_at en base ->w2n base<=w2n heap_limit ->w2n a+8<=w2n base ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys root_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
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
End Qz18d0.

Module Qz18d1.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18d0.
Example witness_registration_names:forallb(fun key=>forallb(Qz2f5.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode (warm:bool) body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (bytes:N) nib rv (owns:word 64->N->Prop):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity) _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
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
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply (account_witness_mode true after_block_read);now left. Qed.

Theorem account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(account_witness_registered_owned input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
Qed.
End Qz18d1.

Module Qz18d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Local Opaque functions keeps_key Qz2f5.entry_ok after_fork_routine forallb.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qz9ec.
Import Qzfdd Qz29d Qzd06.
Local Transparent guest_table.
Import Qzea5 Qz891.
Theorem output_descendant_nibble_origin input ctxt s0 k init en p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init init ->reached output_init init p en ->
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
End Qz18d2.

Module Qz18d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz1d Qz3 Qz5 Qz1 Qz17 Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz156a Qzced Qz99a Qz6b7 Qzfd7 Qz99b Qz1569 Qz46b Qz29d Qz31f Qz3a5 Qzdf9 Qz2a3 Qz4b9 Qz18be Qz12c7 Qz175d Qz18cd Qz18bb Qz1502 Qzdfe Qz17e Qz1a2 Qz945 Qzf0b Qz175c Qz18b4 Qzd6b Qz67b Qz162 Qz1599 Qzd68 Qzd62 Qz46 Qzdb Qz2ff Qzd6a Qzd63 Qz9ec Qz1822 Qz18a4 Qz45b Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz18cf Qz18d1 Qz9b7 Qz1543 Qz60f Qzd0d Qzd19 Qz186f Qz9e3 Qz436 Qz891 Qz18d2 Qz146f Qzcec Qz1830 Qz15f6 Qz944 Qz481 Qz484 Qz903 Qz45f.

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1d.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(output_nibble_order input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply (Bound nib);rewrite (output_descendant_nibble_origin input ctxt s0 k out en p D R Later) in N;exact N].
Qed.
Lemma witness_flow_return {F}(en z:state 64 F) r:
code en=guest_table ->evaluate(after_block_read,en)=(r,z) ->launch_flow r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_free_sound (after_block_read,en) C ltac:(vm_compute;reflexivity) _ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & b & ls & rt & val & mid & last & _ & _ & _ & _ & _ & _ & Tail & _).
exfalso;exact(return_not_none _ _ _ Tail).
Qed.

Theorem owned_witness_scan input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->launch_flow r ->lower<=clock z ->scan en ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut (Gr & Ix).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as C.
destruct(witness_flow_return en z r C Run Flow)as[v ->].
split;[split|].
- refine(account_witness_registered_owned input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia) ltac:(lia) ltac:(lia) U P Gr Run Cut).
apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- refine(account_witness_index_separation input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia) ltac:(lia) ltac:(lia) U P _ Before Buf Ix Run Cut).
exact(conj(runtime_table_restriction en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & End & Top & _).
intros a A;assert(Bounds:w2n pl<=w2n a /\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
apply(witness_word_kept en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia) Nib);try assumption;lia.
Qed.


Theorem ordinary_witness_scan input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->launch_flow r ->lower<=clock z ->scan en ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(owned_witness_scan input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qz18d3.

Module Qz18d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.

Fixpoint phrase_tree_check (phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat) f:bool:=
if leaf f then true else if arithmetic_reader 8 f then true else match fuel with
|O=>false
|S n=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check (fun q=>phrase q ||pure_statement q) (phrase_tree_check phrase leaf n) body
|None=>false end end.

Theorem checked_phrase_tree {F} root(start:state 64 F)(P:state 64 F->Prop) lower phrase leaf:
mapped start ->
(forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->launch_flow r ->lower<=clock z ->P u ->P z) ->
(forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->calls_here q f xs ->
Qz7e.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z) ->
forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->
calls_here q f xs ->Qz7e.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;
cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;
try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;
try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same call z Mu (arithmetic_reader_sound 8 f Read _ _ _ _ Look call z r (proj1 Mu) Eval) D B Live)].
- discriminate Pass.
- destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(entry_reached root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:preserves_phrase p call P p).
{ refine(mapped_invariant_check p call P _ (phrase_tree_check phrase leaf n) p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test (reached_trans _ _ _ _ _ _ Root V)Run Out ltac:(lia) Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good (reached_trans _ _ _ _ _ _ Root V) H En Run Out ltac:(lia)
(Same s entry (path_mapped p call _ _ Mu V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow || contradiction.
Qed.
Definition call_tree_check:=phrase_tree_check(fun _=>false).
Definition checked_call_tree {F} root(start:state 64 F) P lower leaf M Same:=
checked_phrase_tree root start P lower (fun _=>false) leaf M Same (fun q u r z Bad=>ltac:(discriminate)).
End Qz18d4.

Module Qz18d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzdf9 Qza4.
Lemma premessage_scratch_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & Eq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg [L Top];pose proof(Apart _ _ _ _ (active_key_region bs pl rows n bo arr tx log builder) Seg)as Sep.
unfold segment_apart in Sep;apply Keep;lia.
Qed.
Theorem premessage_scratch_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->unchanged_around_bytes s t (w2n(block_key_address bs))52 ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Lo Roof Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(premessage_scratch_field s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs & Cr).
destruct(premessage_scratch_field s t bs pl rows n bo arr tx log builder hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Lo Roof Keep)as(As & Ar).
destruct(premessage_scratch_field s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz18d5.

Module Qz18d6.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Lemma premessage_block_peers {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec tx_rows ->leaf_table_slot s tx(record_offset spec)(table_address q) ->
truncate_row s hp q ->leaf_table_slot s bs 72(table_address r) ->truncate_row s hp r ->
apart_from(instance_segments q)r /\w2n bs+80<=w2n(table_address r).
Proof.
intros(h & old & fresh & H & Al & Lim & BsLo & TxLo & BG & TG & Block & Tx & ND & Group & Bounds) Ptr In Sq Rq Sr Rr.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(pre & ab & post & Eo & Sb & _).
destruct(row_binding_member s tx _ fresh spec Tx In)as(pr & aq & ps & Ef & Sa & _).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb & Away).
assert(Eb:r=ab)by(apply(reusable_address_unique s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset account_index_table)with 72 in *;congruence).
assert(Ea:q=aq)by(apply(reusable_address_unique s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address ab) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in *;destruct Rb as(Base & _);unfold sourceBase in Base;lia.
Qed.
End Qz18d6.

Module Qz18d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf81 Qze1d Qzd6b.
Import Qze58 Qze20 Qzf12 Qzf80 Qzf76 Qzf11.
Theorem older_key_read_mark {F}(s t:state 64 F)owner hp item off name key:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner off(table_address item) ->
truncate_row s hp item ->w2n key+table_bytes item+7<=w2n(table_address item) ->
has_word s(strlit name)key ->evaluate(mark_read_call off name,s)=(None,t) ->
exists stop out,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address out=table_address item /\table_bytes out=table_bytes item /\truncate_row t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(returning_mark_read s t _ name owner (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
pose proof(truncate_row_frame s en hp item Entry Row)as Re.
destruct(setter_layout_globals en fin hp rv Me He Al Lim Body)as(_ & stop & P & A & Span).
assert(Pt:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact P).
destruct(public_set_relative_key en fin hp item key _ rv Re He Al Lim (or_introl Older) Me T K V Body)as[Same|(ns & ord & endp & Hp & _ & Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(widen_truncate_row t hp stop item(proj1 Span)(truncate_row_frame fin t hp item Exit Same)).
- unfold heap_ptr_at in Hp;rewrite P in Hp;injection Hp as <-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(truncate_row_frame fin t stop _ Exit Grown).
Qed.
End Qz18d7.

Module Qz18d8.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz18d6 Qzdfa Qz115a Qzf12 Qze20 Qz115b.
Theorem premessage_block_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros M G (hc & c & Hc & Sc & Rc & Wc & Floor) ((ha & a & Ha & Sa & Ra & Wa) & hp & r & H & Sr & R & Width) Low High Addr Run.
pose proof G as(h & old & fresh & Pg & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds).
unfold heap_ptr_at in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as <-;injection Hc as <-;injection Ha as <-.
destruct(premessage_block_peers s bs pl rows n bo arr tx log builder hp a r (Build_record_table 8 20 24 32) G H (or_introl eq_refl) Sa Ra Sr R)as(AwayA & Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(premessage_block_peers s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC & _).
destruct(mark_active_block_read s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt & Outer).
destruct(returning_block_mark s t bs (table_address r)ret (proj1 M) BG Sr Run)as(en & fin & rv & key & Entry & Exit & Key & T & K & V & Body).
unfold has_word in Key,Addr;rewrite Addr in Key;injection Key as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
pose proof(truncate_row_frame s en hp r Entry R)as Re.
destruct(setter_layout_globals en fin hp rv Me He Al Lim Body)as(_ & stop & Pf & As & Span).
assert(Pt:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment en fin hp r addr (n2w 1) rv (proj1 Re) He Lim Me T K V Body)as Keep.
assert(Peer:forall q,truncate_row s hp q ->apart_from(instance_segments q)r ->truncate_row t stop q).
{ intros q Rq Away;apply(widen_truncate_row t hp stop q (proj1 Span));apply(truncate_row_segments s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ & W & Str & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L & Nn & End).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End (proj1(apart_as_segments _ _)Away b len Seg) Word). }
assert(TxSlot:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Off (D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite(Outer tx 72 _ (or_intror(conj eq_refl eq_refl)));[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia) Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia) Sa)(conj(Peer a Ra AwayA) Wa)))|].
assert(Bslot:leaf_table_slot t bs 72(table_address r)).
{ destruct Sr as(D & Cell);split;[now rewrite Dom|].
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
unfold gas_cell in *;rewrite(Outer _ _ _ O);[exact Cell|unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+table_bytes r+7<=w2n(table_address r))by(rewrite Width;lia).
destruct(public_set_relative_key en fin hp r addr (Word(n2w 1)) rv Re He Al Lim (or_introl Older) Me T K V Body)as[Same|(ns & ord & endp & Pe & _ & Grow)].
+ exists stop,r;exact(conj Pt(conj Bslot(conj(widen_truncate_row t hp stop r (proj1 Span)(truncate_row_frame fin t hp r Exit Same))Width))).
+ unfold heap_ptr_at in Pe;rewrite Pf in Pe;injection Pe as <-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(truncate_row_frame fin t stop _ Exit Grow) Width))).
Qed.
End Qz18d8.

Module Qz18d9.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Lemma premessage_field_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & Eq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
intros b len a Seg [L Top];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(First & Width & End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem premessage_indexes_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(premessage_field_words s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(premessage_field_words s t bs pl rows n bo arr tx log builder hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(premessage_field_words s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qz18d9.

Module Qz18da.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qz18d9 Qz1155 Qz115a.
Theorem premessage_witness_indexes input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->linked_code_cache en tx(block_key_address bs) ->read_indexes en bs tx ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
linked_code_cache last tx(block_key_address bs) /\read_indexes last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(premessage_indexes_words en last bs pl rows n bo arr tx log builder hp next G Hp H (proj1 Span) Cache Indexes Dom Byte Old).
Qed.
End Qz18da.

Module Qz18db.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qz18d8 Qz18da Qz1155 Qz115a Qz1157.
Definition indexed_transaction_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
active_block_transaction_tables s bs pl rows n bo arr tx log builder /\linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx.
Lemma indexed_transaction_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
state_frame t=state_frame s ->indexed_transaction_tables s bs pl rows n bo arr tx log builder ->indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros E(G & Cache & Ix);split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(linked_cache_state_frame s t _ _ E Cache)(read_indexes_state_frame s t _ _ E Ix))].
Qed.
Theorem indexed_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
indexed_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
indexed_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- exact(indexed_transaction_frame st last bs pl rows n bo arr tx log builder Eq G).
- destruct(indexed_transaction_frame st en bs pl rows n bo arr tx log builder Entry G)as(MarkG & Cache & Ix).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(premessage_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(indexed_transaction_frame fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw & Cw & Iw).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(active_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(premessage_witness_indexes input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(indexed_transaction_frame done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
Qed.
End Qz18db.

Module Qz18dc.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz18d6 Qzdfa Qz115a Qzf12 Qze20 Qz115b.
Import Qz18d7 Qz18db Qze6f.
Theorem premessage_code_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->indexed_transaction_tables s bs pl rows n bo arr tx log builder ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros M (G & (hc & c & Hc & Sc & Rc & Wc & Floor) & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Key Run.
pose proof G as(hp & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds).
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
set(buf:=block_key_address bs)in *.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((Off & Nn & Or) & _ & _ & _) & _).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(mark_active_code_key s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt & Outer).
destruct(older_key_read_mark s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia) Key Run)as(stop & out & P & Al0 & Grow & Same & Size & Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Record:forall base len off tab,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->leaf_table_slot s base off tab ->leaf_table_slot t base off tab).
{ intros base len off tab O Off (D & V);split;[now rewrite Dom|unfold gas_cell in *;rewrite(Outer base len _ O);[exact V|unfold contained_word;destruct(Bounds _ _ O)as(_ & _ & Top);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(returning_mark_read s t 40 "k" tx (table_address c)buf (proj1 M) TG Sc Key Run)as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
pose proof(reusable_set_segment en fin hp c buf (n2w 1)rv (proj1(truncate_row_frame s en hp c Entry Rc)) He Lim Me T K V Body)as Keep.
pose proof(seed_runtime_group s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & E & S0 & _).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->truncate_row s hp q ->table_bytes q=20 ->truncate_row t stop q).
{ intros q Iq Rq Width;assert(Ne:table_address c<>table_address q)by(intro Eq;pose proof(reusable_address_unique s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(widen_truncate_row t hp stop q(proj1 Grow));apply(truncate_row_segments s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B & W & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep B Str base len Seg)as(Low & Bytes & End).
change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(apart_as_segments _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia) Sc)|exact(conj Ro(conj(eq_trans Size Wc) Floor))]].
- split.
+ exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia) Sa)(conj(Peer a (Member tx tx_rows fresh (Build_record_table 8 20 24 32) a Ri Tx (or_introl eq_refl) Sa Ra) Ra Wa) Wa))).
+ exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia) Sb)(conj(Peer b (Member bs _ old _ b L Block Bin Sb Rb) Rb Wb) Wb))).
Qed.
End Qz18dc.

Module Qz18dd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(active_table_frame s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qz18d5 Qz18dc Qz18db Qz115a Qz1155 Qz1157.
Lemma indexed_transaction_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
indexed_transaction_tables s bs pl rows n bo arr tx log builder ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros(G & C & I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(linked_cache_frame s t _ _ C Gl Dom Byte Mem)(read_indexes_data s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem premessage_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->indexed_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->indexed_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(indexed_transaction_data s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(indexed_transaction_data s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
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
destruct(indexed_transaction_frame en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0 & Ce & Ie);pose proof Ge0 as(hp & _ & _ & H & _);
assert(Hz:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite Gz;exact H);
pose proof(premessage_scratch_indexes entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz (N.le_refl _) Ce Ie (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Lo Floor Around)as Both;
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(premessage_code_mark u mid bs pl rows n bo arr tx log builder Mu (indexed_transaction_frame z u bs pl rows n bo arr tx log builder eq_refl (conj Gz0 Both)) Key Write)as Gm.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(indexed_transaction_data mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qz18dd.

Module Qz18de.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qzefa Qzefd Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1156.
Import Qze58.
Import Qz6b5 Qzd64 Qzc30 Qz9b5 Qz6b1 Qz1159 Qz1158 Qzc2f Qz9fa.
Import Qze1e Qzae6 Qz1305.
Theorem first_mark_linked_row {F}(s t:state 64 F)owner hp tab stop row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n heap_limit ->
record_offset row+8<=72 ->row_compatible row ->stored_record_table s owner tab stop row ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
globals t=globals s /\exists item,leaf_table_slot t owner(record_offset row)(table_address item) /\
table_address item=tab /\table_bytes item=record_key_size row /\truncate_row t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0048.Qzae6.confined_first_mark s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia) Gap Lim Off Stored Key Run)as(G & SlotT & _).
destruct Stored as(Slot & Span & Empty).
destruct(empty_row_instance s tab stop row ltac:(lia) Compat Empty)as(item & Addr & Size & Str & Before).
destruct(returning_mark_read s t _ name owner tab key (proj1 M) Ts Slot Key Run)as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(R:reusable_instance_ready en stop item).
{ change(instance_ready(state_frame s)stop item)in Before;rewrite <-Entry in Before;destruct Before as(B & W & Wide & C);split;[exact B|split;[exact W|split;[exact Wide|now apply fresh_contents_reusable]]]. }
assert(Root:root_known_empty en(table_address item)).
{ rewrite Addr;change(root_known_empty(state_frame en)tab);rewrite Entry;destruct Empty as(ks & ns & ord & half & _ & _ & Root & _);exact Root. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
rewrite <-Addr in T.
destruct(empty_linked_set en fin stop item _ rv R Root Me T V Body)as(_ & Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(widen_truncate_row t stop hp item (proj1 Lim));exact(truncate_row_frame fin t stop item Exit Row).
Qed.
End Qz18de.

Module Qz18df.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzc2f Qz9ec.
Import Qzd5d Qz1158.
Import Qz1159 Qz1155 Qz115a Qzcff Qz9b5.
Import Qz50 Qz993 Qz6b0 Qz18de Qzd1c Qz6b1 Qzc30 Qzd64 Qz889 Qz1305.
Theorem first_mark_lookup_rows {F}(start sys mid mark after:state 64 F)target lower bs:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
evaluate(Qz996.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\linked_code_cache after tx(block_key_address bs) /\read_indexes after bs tx.
Proof.
intros M B At U S Time Base Init (h & Ph & Floor) New E Key Mark.
destruct(fresh_call_block_frame start sys mid lower M B At U S Time New)as(tx & Ptr & Ts & Gbs & Dmid & _ & Older).
change(heap_ptr_at sys h)in Ph;unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & _ & Step & To & Hp & Al & Lim & Rows).
rewrite Ts in To;injection To as <-.
assert(MarkM:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact(mapped_preserved _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
change(records_in_order(state_frame mid)tx (heap_next tx(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & stop & Start & Stored & Bound & More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(first_mark_linked_row mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change(8+8<=72);lia) (Qzd64.tx_row_compatible row In) Stored Key Mark)as(Gl & item & Slot & Addr & Width & R).
assert(Ha:heap_ptr_at after hp)by(unfold heap_ptr_at;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(fresh_first_rows start sys mid mark after target M B At New E Key Mark)as(o & top & src2 & end2 & _ & _ & Before & Span & _ & T2 & H2 & _ & _ & Later).
rewrite Ta in T2;injection T2 as <-;unfold heap_ptr_at in H2;rewrite Ha in H2;injection H2 as <-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct & ce & Code & Gap & End).
assert(One:records_in_order after tx ct ce [codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(ordered_linked_row after tx ct ce hp [codeRow] codeRow ltac:(lia) End (Qzd64.tx_row_compatible _ (or_intror Member)) (or_introl eq_refl) One)as(c & Sc & Rc & Wc & Lc).
assert(Ib:initial_block_tables mid bs)by(apply(initial_block_tables_frame sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(initial_block_tables(state_frame mid)bs)in Ib;rewrite <-E in Ib.
destruct(fresh_mark_block_frame start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_ & D & _ & Keep).
assert(Ia:initial_block_tables after bs)by(apply(initial_block_tables_frame mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(fresh_block_lookup_row after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qz18df.

Module Qz18e0.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzc2f Qz9ec.
Import Qzd5d Qz1158.
Import Qz1159 Qz1155 Qz115a Qzcff Qz9b5.
Import Qz50 Qz993 Qz6b0 Qz18de Qzd1c Qz6b1 Qzc30 Qzd64 Qz889 Qz1305.
Import Qz5c4 Qz67a Qz9fd Qz67b Qz18df Qz18d7 Qzd6a Qze60 Qzae5 Qz9f7 Qze5.
Theorem second_mark_lookup_rows {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
evaluate(Qz996.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->active_block_transaction_tables second bs pl rows n bo arr tx log builder ->
96<=w2n target ->w2n target+24<=w2n bs ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(first_mark_lookup_rows start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o & To & _ & Acc & _).
destruct(fresh_first_rows start sys mid mark after target M Base At New E Key Mark)as(owner & hp & src & edge & Ma & _ & Before & Span & Limit & Ts & H & Slot & Live & Later).
pose proof G as(h & _ & _ & Hg & Al & _ & Bg & Tg & _ & Tx & _).
change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as <-;injection To as <-.
change(heap_ptr_at(state_frame second)h)in Hg;rewrite Frame in Hg;change(heap_ptr_at after h)in Hg;unfold heap_ptr_at in Hg;rewrite H in Hg;injection Hg as <-.
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H).
destruct(account_reads_frame after second tx Frame Acc)as(h & item & Ptr & Si & Row & Width);unfold heap_ptr_at in Ptr;rewrite Hs in Ptr;injection Ptr as <-.
assert(Src:leaf_table_slot second tx 8 src)by(change(leaf_table_slot(state_frame second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:table_address item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(older_key_read_mark second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia) Addr Run)as(stop & out & P & _ & Grow & Aout & Wout & R).
destruct(mark_active_address second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia) Addr Run)as(Gt & Keep).
assert(Sout:leaf_table_slot t tx 8(table_address out)).
{ rewrite Aout;destruct Si as(D & V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold gas_cell in *;rewrite(Keep tx 72 _ (or_intror(conj eq_refl eq_refl)));[exact V|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct & ce & Code & Gap & End).
assert(Cs:stored_record_table second tx ct ce codeRow)by(change(stored_record_table(state_frame second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:live_heap_table second edge src 20 24)by(change(live_heap_table(state_frame second)edge src 20 24);rewrite Frame;exact Live).
pose proof(live_mark_keeps_later_row second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia) Before Gap ltac:(lia) ltac:(cbv[codeRow record_offset];lia) Src Ls ltac:(unfold table_key_width;lia) Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce [codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(ordered_linked_row t tx ct ce stop [codeRow] codeRow ltac:(lia) ltac:(lia) (Qzd64.tx_row_compatible _ (or_intror In)) (or_introl eq_refl) One)as(c & Sc & Rc & Wc & Lc).
destruct(fresh_two_marks_frame start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0 & Old).
destruct Floor as(h & Ph & Bound);unfold heap_ptr_at in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_ & Dom & _ & Mem).
assert(It:initial_block_tables t bs)by(apply(initial_block_tables_frame sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(block_key_address bs)+59<=w2n(table_address c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(fresh_block_lookup_row t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qz18e0.

Module Qz18e1.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz1131.
Import Qz18e0 Qz115a Qz1155.
Theorem returning_system_indexed_lookup input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
exists st last rv target tx log builder,has_word sys(strlit "target")target /\memory st target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\linked_code_cache st tx(block_key_address bs) /\read_indexes st bs tx /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qzae6.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st target=memory sys target)by(exact(system_marks_operand_word start sys mid mark after second st target lower tx h M (declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) ltac:(lia) ltac:(lia) ltac:(lia))).
assert(Fsite:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(second_mark_lookup_rows start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M (declaration_base _ _ _ D) Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_ & Cache & Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High (conj Post (conj Cache(conj Indexes(ex_intro _ result (conj Final Cont)))))))))))).
Qed.
End Qz18e1.

Module Qz18e2.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qz1132 Qz1133 Qz1134 Qzced.
Import Qz18db Qz18d9 Qz18e1.
Theorem returning_indexed_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
exists lookup codefin cv target tx log builder,has_word sys(strlit "target")target /\memory codefin target=memory sys target /\reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\indexed_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(returning_system_indexed_lookup input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & Cache & Ix & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(indexed_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P (conj G(conj Cache Ix)) Floor Addr Low ltac:(lia) Read End)as After.
destruct(indexed_transaction_frame last result bs pl rows n bo arr tx log builder Final After)as(Gr & Cr & Ir).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(active_code_operand lookup codefin bs pl rows n bo arr tx log builder cv target (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At CodeAt)) Gl Buf BlockOrder KeyEnd Code ltac:(lia) ltac:(lia)),(Keep target ltac:(lia));change(memory(state_frame result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(active_block_lookup_operand input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(premessage_indexes_words result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn (proj1 Span) Cr Ir Dom Byte (fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End Qz18e2.

Module Qz18e3.
Import Qzd6b Qzd67 Qzde9.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdfe.
Import Qz1135 Qz10f1 Qz1136 Qzce4 Qz9b6.
Import Qz18dd Qz18e2 Qz18db Qz18d9 Qz1155 Qz115a Qzd6c Qz843 Qzd91.
Definition wrapper_lookup_facts {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx) /\
(w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160)).
Theorem returning_wrapper_lookup_facts input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first /\wrapper_lookup_facts wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(returning_indexed_code_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof(proj1 Group)as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(premessage_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
destruct(indexed_transaction_frame codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr & Cr & Ir).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(recover_relative_route _ _ _ _ (function_body guestFn_process_unchecked_system_transaction) start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M) At W)as(par & Self & Path).
pose proof(system_body_same_entry sys par (proj1 Ms) Self)as <-.
assert(Twarg:has_word wrapper(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Target).
pose proof(system_message_target_binding start wrapper msg target lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(state_frame ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(seed_runtime_message wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(premessage_indexes_words ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia) Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold load_table,gas_cell in *;rewrite FirstSlot,OtherSlot;cbn;lia.
Qed.
End Qz18e3.

Module Qz18e4.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.

Import Qz1445 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz9dc Qz65a Qz5f6 Qz5f7 Qz9ff Qz63b Qz154.
Import Qz145e Qz145f Qz973 Qz972 Qze55 Qzefd Qz634 Qz63d Qz5f9 Qz9e5.
Import Qzc30 Qz1571.
Import Qze74 Qzdcf Qz2ff Qz5f Qze69 Qz3a5 Qzd87 Qz4d2 Qz4d5 Qz1425 Qz1c8.
Import Qzd95.
Import Qz155a Qz3a4.
Import Qz1572 Qzd88 Qz131 Qz4d6 Qz2a3.
Import Qzde9 Qzefa.
Import Qz1589 Qz158a Qzf3b Qze5 Qzf3d Qz2a5 Qzd8a.
Import Qzf76 Qza4 Qzdfe.
Import Qzf17 Qz152 Qzda Qze84 Qz684 Qz2e4 Qz1775 Qzdea Qzd6c Qz4c Qzca Qz18e3 Qz2f5 Qz4c8 Qz4c6 Qz1778 Qz352 Qz2f9.
Import Qz954 Qz657 Qz356 Qz40a Qz357 Qz72 Qz4b ProtectedGlobal Qz461.
Definition empty_account_calls:=add_arena_routine allocator_only (strlit "acct_new").
Lemma empty_account_heap_check:arena_check empty_account_calls(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma empty_account_floor {F} low:@credit_effect(allocated_through low) F (function_body guestFn_acct_empty).
Proof.
refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ empty_account_heap_check).
exact(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F allocator_only (strlit "acct_new")(allocator_heap_floor low)).
Qed.
Lemma empty_account_alignment {F}:@credit_effect aligned_heap_global F (function_body guestFn_acct_empty).
Proof.
refine(credit_check_sound _ unrelated_heap_alignment _ _ _ empty_account_heap_check).
exact(@extend_credit_env aligned_heap_global unrelated_heap_alignment F allocator_only(strlit "acct_new")allocator_aligned_heap).
Qed.
End Qz18e4.

Module Qz18e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.

Import Qz18d4.
Theorem checked_callee_tree {F}(x z:state 64 F) f args b ls rt r (P:state 64 F->Prop) lower phrase leaf n:
let call:=set_locals ls(dec_clock x)in
mapped call ->
(forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->launch_flow r ->lower<=clock z ->P u ->P z) ->
(forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->calls_here q g xs ->
Qz7e.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t) ->
leaf f=false ->phrase_tree_check phrase leaf (S n) f=true ->
Qz7e.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass (vs & Args & Look & Tick) Eval Flow Cut Live.
rewrite(proj1 Mu:code x=guest_table)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same call z Mu (arithmetic_reader_sound 8 f Read _ _ _ _ Look call z r (proj1 Mu) Eval) D B Live). }
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:preserves_phrase b call P b).
{ refine(mapped_invariant_check b call P _ (phrase_tree_check phrase leaf n) b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped b call _ _ Mu V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow || contradiction.
Qed.
End Qz18e5.

Module Qz18e6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ca Qz45b Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz7e Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qz4b Qz162 Qzc2d Qzc30 Qz46 Qz1 Qz2b7 Qz2ff Qz22 Qz5 Qz3 Qz6cc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz4c9 Qz18d4 Qz464 Qz51 Qz50 Qz18c0 Qz31f Qz9ff Qzdf8 Qz12c7 Qz2a5 Qz2f5 ProtectedGlobal Qz18e4 Qz954 Qz31c Qz945 Qz17bd Qz1a2.
Import Qz9b7 Qz45f Qz972 Qz18c5.
Definition account_witness_site(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Lemma account_witness_site_exact q:account_witness_site q=true ->q=after_block_read.
Proof.
unfold account_witness_site;repeat match goal with
| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose [and] H;
repeat match goal with H0:bool_decide(_ = _)=true |- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit
["sk_make";"acct_empty"]).
Definition account_atom q:=account_witness_site q ||dispatch_set_site q.
Definition account_call_site q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=dispatch_set_call tab).
Example account_calls_checked:forallb(phrase_tree_check account_atom account_leaf 6)
(map strlit ["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma account_writer_checked f:dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
phrase_tree_check account_atom account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold dispatch_data_writer in Pass;apply existsb_exists in Pass as(g & In & E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(function_body guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma empty_registered_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->Qz7e.entry_call x(strlit "acct_empty")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan (Gr & Ix) Region Pl Bo.
destruct(quiet_call_finishes_as_return x z (strlit "acct_empty") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
destruct(empty_account_floor (w2n h)call z _ M (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Eval I)as(top & Top & Grow).
destruct(empty_account_alignment call z _ M (ex_intro _ h(conj Ptr Al)) Eval I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
- refine(registered_scan_message_field call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia) ltac:(lia) ltac:(lia)
M Gr Ix Region Ptr Top Align Grow _ D B (fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(full_globals_sound k _ (preserves_key_sound k 5) (function_body guestFn_acct_empty) (Keys k K) call z _ (proj1 M) Eval).
- intros a [L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Import Qz18e5.
Theorem dispatch_account_scan {F}(x z:state 64 F) lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->scan u ->scan t /\forall a,wrapper_saved_word pl bo a ->memory t a=memory u a) ->
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz7e.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->scan sub ->
scan t /\forall a,wrapper_saved_word pl bo a ->memory t a=memory sub a) ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s /\forall a,wrapper_saved_word pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut (conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B (Gr & Words).
split;[exact(registered_scan_same_data u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time (Gr & Words);apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next & Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(registered_scan_same_data u (set_locals ll(dec_clock u)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time Gsub)as(Next & Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(registered_scan_same_data fin (set_locals(locals u)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time (Gr & Words).
assert(Next:scan t /\forall a,wrapper_saved_word pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(empty_registered_scan u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ (M:mapped call) At) En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End Qz18e6.

Module Qz18e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18d3 Qz9b7 Qz18d4 Qz18c0 Qz466 Qz461 Qz464 Qz52 Qz51 Qz50 Qz1a3 Qz7e Qz31f Qz9ff Qz45f Qz45b Qz4b3 Qz17 Qz1d Qz19d Qz2ff Qzde9 Qz162 Qz18a4 Qzf0b Qz13e7 Qz1 Qz5 Qz3 Qz63 Qz4b Qz18e6 Qz18e4 Qz954 Qz18ca Qz945 Qz1a2 Qz2a5 Qz2f5 ProtectedGlobal Qz482 Qz12c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Definition deployable_leaf f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "ws_storage_root_of") || bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) deploy=true.
Proof. vm_compute;reflexivity. Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses (Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Definition read_setters_at (root:prog 64):=forall site f args x body ls rt r z,
f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->registered z /\forall a,watch a ->memory z a=memory call a.

Definition read_updates_at (root:prog 64):=read_setters_at root /\
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z /\forall a,watch a ->memory z a=memory x a).



Definition deployable_setters:=read_setters_at deploy.
Definition deployable_updates:=read_updates_at deploy.
Theorem read_observed_at_allocations (root:prog 64)
(Checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root=true)
(Q:state 64 F->Prop) t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry (function_body guestFn_acct_empty)s /\
exists v,evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->read_updates_at root ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time (Updates & Witness) Init InitialQ.
set(P:=fun s:state 64 F=>Q s /\registered s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte (Observe & (Gr & Cat) & W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h (conj Gr Cat) Fr (or_introl Mem) Observe)|].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms (conj Gr Cat) Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,deployable_leaf f=true ->reached root entry site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut (Observe & Reg & W).
unfold deployable_leaf in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter ||apply bool_decide_spec in Storage.
+ destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R & K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+ subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "ws_storage_root_of") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(Witness _ call z v (or_intror eq_refl) Root Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ call z v (or_intror eq_refl) Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "acct_empty") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(empty_account_floor (w2n h)call z _ Mx (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Ev I)as(top & Top & Grow).
destruct(empty_account_alignment call z _ Mx (ex_intro _ h(conj Ptr Al)) Ev I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(full_globals_sound k _ (preserves_key_sound k 5) (function_body guestFn_acct_empty) (Keys k K) call z _ (proj1 Mx) Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame (or_intror(conj Inside(ex_intro _ v Ev))) Observe)|].
split;[refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite <-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,account_witness_site q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
launch_flow r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut (Observe & Reg & W);apply account_witness_site_exact in Match;subst q.
destruct(witness_flow_return x z r (path_code _ _ (proj1 M) _ _ At) Ev Flow)as[v ->].
destruct(Witness _ x z v (or_introl eq_refl) At Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ x z v (or_introl eq_refl) At Ev Cut Reg Observe)|].
exact(conj R (fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:preserves_phrase root entry P root).
{ apply(mapped_invariant_check root entry P pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms (arithmetic_read_only_sound no_reads no_reads_sound p Pure s z o (proj1 Ms) Ev) D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(entry_reached root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(checked_phrase_tree root entry P lower account_witness_site deployable_leaf M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x (set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At) eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl))) Run I).
Qed.
Theorem read_observed (root:prog 64)
(Checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root=true)
(Q:state 64 F->Prop) t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz7e.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->read_updates_at root ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(read_observed_at_allocations root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.




End Registration.
End Qz18e7.

Module Qz18e8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Theorem mixed_insert_preserves_directory {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall x,query_words key(table_bytes dst)x ->exists b n,other_segments owns rows b n /\contained_word b n x) ->
w2n key+table_bytes dst<=dimword 64 ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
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
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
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
assert(Q:forall x,query_words key(table_bytes dst)x ->exists b n,other_segments protected rows b n /\contained_word b n x).
{ intros x X;destruct(Query x X)as(b & n & [O|Peer] & W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(insert_block_row_with_reusable_peers s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width (proj1 Dir) Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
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
End Qz18e8.

Module Qz18e9.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz1758 Qz11fa.
Import Qzd78.
Import Qz1759.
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
End Qz18e9.

Module Qz18ea.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz66d Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz18cb Qz1757.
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
End Qz18ea.

Module Qz18eb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.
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
End Qz18eb.

Module Qz18ec.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18cb Qz1757.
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
End Qz18ec.

Module Qz18ed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18e7 Qz18a4 Qzf0b Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qz2ff Qz17 Qz972 Qz973 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz7e Qz19d Qz1a3 Qz31f Qz46 Qz1 Qz5 Qz3 Qz162 Qz67b Qz183 Qz51 Qz945 Qz1a2 Qz482 Qz12c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz18c8 Qz18c5 Qz654 Qz320 Qz2f4 Qz6b8.
Definition foreign_read_site q:=match q with
|Call _ f _ |DecCall _ _ f _ _=>named_setter f &&negb(read_mark q)
|_=>false end.
Example deploy_reads_only:forallb(excluded_entry foreign_read_site deploy_member)(functions guestAst)=true /\
excludes_site foreign_read_site deploy_member deploy=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition creation_read_root (p:prog 64):=p=deploy \/p=function_body guestFn_get_account \/p=function_body guestFn_get_pre_state_account.
Lemma creation_read_key {F}(root:prog 64)(en u:state 64 F) key actual:creation_read_root root ->
code en=guest_table ->has_word en(strlit "addr")key ->reached root en setter u ->has_word u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity) ltac:(destruct Source as[->|[->| ->]];reflexivity) At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root en site x C ltac:(destruct Source as[->|[->| ->]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(read_key_at_site root en key C ltac:(destruct Source as[->|[->| ->]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold matches_dispatch_set in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply matched_arguments in Args;
cbn[calls_here]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(account_setter_entry x f _ _ _ (path_code _ _ C _ _ Visit) Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn [table_source] in Arg;unfold has_word in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem read_set_destination {F}(root:prog 64)(s u:state 64 F):creation_read_root root ->
code s=guest_table ->reached root s setter u ->
exists field holder tab key,(field=Qz972.transaction_reads \/field=block_reads) /\
field_table_entry u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents root s u setter
C ltac:(destruct Source as[->|[->| ->]];reflexivity) ltac:(destruct Source as[->|[->| ->]];reflexivity) At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_set_sites_checked) root s site caller C ltac:(destruct Source as[->|[->| ->]];first [exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity]) Visit)as Good.
assert(Mat:deploy_fields args=true).
{ destruct site;cbn [calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(deploy_fields args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold deploy_fields in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:matches_table ?f ?xs=true |- _ =>
rewrite(matched_arguments f xs H)in Enter;
destruct(account_setter_entry caller f setter ls rt (path_code _ _ C _ _ Visit) Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Definition deployable_key_region {F}(en:state 64 F) bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),has_word en(strlit "addr")key /\
runtime_tables_owning en bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem creation_read_setters {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_setters_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched (arg & Addr & Operand) site f args x body ls rt r z -> At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Effects:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->contained_word b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key root en call arg key Source (proj1 M) Addr Inside Key)as ->;destruct Operand as(Fit & Words).
exact(registered_transaction_owned_set_mode false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(Build_record_table 8 20 24 32) dst arg (n2w 1) v owns Sub Mx Reg ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key root en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(registered_block_query_set_mode false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
account_index_table dst arg (n2w 1) v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity) Slot
(or_introl Operand) Dst Key Val Ev). }
destruct Effects as(Final & Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b & len & O & C);exact(Keep b len a O C).
Qed.
Theorem deployable_read_setters {F}(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(creation_read_setters deploy);left;reflexivity. Qed.
End Qz18ed.

Module Qz18ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.

Import Qz18ac Qz18ad Qz161 Qz1642.
Import pan_commonProps.
Import Qz18b0 Qz18af Qz1444 Qz14f4.
Theorem creation_set_keeps_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else row<>modified_account_spec) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx bound ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx bound Seed D B Field);intros item Cell Ready.
exact(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item bound R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s bound item Ready) M T K V Run).
Qed.

Theorem carried_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->creation_account_row s tx bound ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
creation_account_row t tx bound.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Own TxEnd Seed D B Keep.
apply(creation_account_row_frame s t tx bound Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s bound r b len Ready Seg)as(L & H).
unfold segment_apart in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.

Lemma account_row_at_heap {F}(s:state 64 F)bs tx msg fence first owns bound hp:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
creation_account_row s tx bound ->creation_account_row s tx hp.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Ptr (r & Slot & Ready).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(In:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx In)as(pre & q & post & Eq & (_ & Field) & _).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(gas_cell s tx 16=Word(table_address q))in Field.
pose proof(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready) ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L & W & S & Min & K & N & O & End & C).
destruct Rq as(_ & _ & _ & _ & _ & _ & _ & Top & _).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qz18ee.

Module Qz18ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz1553 Qzdea Qzefd Qzd65 Qz6b5 Qz15c4 Qz1435 Qzd63.

Import Qz18ac Qz18ad Qz161 Qz1642.
Import pan_commonProps.
Import Qz18b0 Qz18af.
Theorem creation_set_keeps_storage {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else record_offset row<>32) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run (tab & TxName & (Dom & Field) & Root & Below & End) Preserve.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(table_address q);split;[rewrite(block_set_names s t ret M Run) by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold root_known_empty,gas_cell in *.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Import Qz18e7 Qz18a4 Qzf0b Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qz2ff Qz17 Qz972 Qz973 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz7e Qz19d Qz1a3 Qz31f Qz46 Qz1 Qz5 Qz3 Qz162 Qz67b Qz183 Qz51 Qz945 Qz1a2 Qz482 Qz12c7.
Import panLang.
Import Qz18ed Qz45b.

Import Qz18ee.
Theorem creation_read_setter_rows {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\creation_account_row call tx bound) ->storage_before z tx fence /\creation_account_row z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg (Storage & Account).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & _ & Bl & TxFit & _).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
destruct(creation_read_setters root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
_ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_ & Keep).
assert(Preserve:gas_cell z tx 32=gas_cell call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:gas_cell z tx 16=gas_cell call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & K & Val).
- rewrite Ts in G;injection G as <-;split;[exact(creation_set_keeps_storage call z bs tx msg fence first owns false
(Build_record_table 8 20 24 32) dst key (n2w 1) v (proj1 Reg) (or_introl eq_refl) ltac:(discriminate) Slot Mx Dst K Val Ev Storage Preserve)|].
exact(creation_set_keeps_account_at call z bs tx msg fence first owns bound false
(Build_record_table 8 20 24 32) dst key (n2w 1) v (proj1 Reg) (or_introl eq_refl) ltac:(discriminate) Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as <-;split;[exact(creation_set_keeps_storage call z bs tx msg fence first owns true
account_index_table dst key (n2w 1) v (proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(creation_set_keeps_account_at call z bs tx msg fence first owns bound true
account_index_table dst key (n2w 1) v (proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst K Val Ev Account Acct).
Qed.

Theorem creation_cold_setter {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\creation_account_row call tx fence) ->storage_before z tx fence /\creation_account_row z tx fence.
Proof. exact(creation_read_setter_rows root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qz18ef.

Module Qz18f0.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz4b Qz18a5.
Theorem journal_keeps_registered_packet {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IndexGap)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log journal_bytes)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_journal_frame s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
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
exact(conj Packet IndexGap).
Qed.

Theorem journal_keeps_registered_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->owns log journal_bytes ->
(forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Gr & Cat) Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(reserved_tables_across_journal s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);
apply Names;cbn;tauto.
- pose proof Gr as(h & os & fs & ws0 & Ph & _ & _ & _ & Tf & MF & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as <-.
refine(journal_keeps_registered_packet s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop (proj1 Span)
ltac:(lia) Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.

Import Qz18b1 Qz18af Qz18ad Qz46.
Theorem journal_keeps_creation_rows {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
owns log journal_bytes ->w2n log+journal_bytes<=w2n tx ->
w2n cap<=w2n hp ->storage_before s tx fence ->creation_account_row s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
storage_before t tx fence /\creation_account_row t tx cap.
Proof.
intros(h & os & fs & ws & H & _ & _ & Bt & Tf & MF & Ff & Fh & _ & _ & _ & Tx & _ & Group & _) Ptr
Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as <-;split.
- apply(carried_storage_before s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(creation_account_row_frame s t tx cap Account Dom Byte).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
+ intros item Field Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Same:q=item).
{ apply(reusable_address_unique s h cap q item Rq (fresh_instance_is_reusable s cap item Ready)).
change(gas_cell s tx 16=Word(table_address q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(instance_span s cap item b len Ready Seg);apply Write;unfold segment_apart in Far;lia.
Qed.
End Qz18f0.

Module Qz18f1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz973 Qzdb Qz3 Qz1 Qz2f4 Qz7f Qz320 Qz942 Qz196 Qz50 Qz19d Qz31f Qz7e Qz5 Qz1a2.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _ (Seq (If (Cmp asm.NotLower _ _) _ _) _) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition account_row_operand(e:exp 64):bool:=
match e with
| panLang.Load One addr=>
match addr with
| Op asm.Add args=>
match args with
| [a;b]=>match a with
| Var Global g=>match b with
| Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)
| _=>false end
| _=>false end
| _=>false end
| _=>false end
| _=>false end.
Local Definition local_operand key(e:exp 64):bool:=
match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition reads_account_slot(xs:list(exp 64)):bool:=
match xs with [field;key;value]=>
account_row_operand field&&local_operand(strlit "addr")key&&local_operand(strlit "a")value
|_=>false end.
Local Definition account_slot_args:=[gas_load(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition wrong_account_write(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "jset")&&negb(reads_account_slot xs)
|_=>false end.
Local Definition commit_functions:=Eval vm_compute in call_closure 5000 [](Qz942.callees commit).
Local Definition commit_callee f:=existsb(fun k=>bool_decide(k=f))commit_functions.
Local Definition is_jset f:=bool_decide(f=strlit "jset").

Local Example commit_jset_checked:
forallb(declaration_origin journal_set_entry is_jset)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent journal_set_entry(fun _=>false))(fun _=>true)commit=true /\
journal_set_entry commit=false /\journal_set_entry jset=true /\
forallb(excluded_entry wrong_account_write commit_callee)(functions guestAst)=true /\
excludes_site wrong_account_write commit_callee commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_set_decl:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma account_row_operand_checked e:account_row_operand e=true ->e=gas_load(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[account_row_operand]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.

Local Lemma local_operand_checked key e:local_operand key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.

Local Lemma account_slot_args_checked xs:reads_account_slot xs=true ->xs=account_slot_args.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[reads_account_slot];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(account_row_operand_checked a Field),(local_operand_checked _ _ Key),(local_operand_checked _ _ Value).
reflexivity.
Qed.

Theorem commit_jset_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached commit en jset s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key value,memaddrs s(tx+n2w 16)%w /\gas_cell s tx 16=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key /\has_word s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(reached_incoming journal_set_entry (fun _=>false) is_jset Decl Parents
commit en s jset Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_account_write commit_callee Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=account_slot_args).
{ apply account_slot_args_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];cbn[wrong_account_write]in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[gas_load(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(gas_load(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(table_field_loaded caller(strlit "ts")16 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "addr")))as[key|]in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "a")))as[value|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Path),journal_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? C Rest3];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
destruct(shaped_one value(eq_sym C))as(v & ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End Qz18f1.

Module Qz18f2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz2f4 Qz4bf Qz3e Qz942 Qz19d Qz7e Qz5.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation destroy := (function_body guestFn_destroy_account).
Local Abbreviation account := (function_body guestFn_set_account).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _ (Seq (If (Cmp asm.NotLower _ _) _ _) _) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.

Local Definition outside_names:=Eval vm_compute in call_closure 5000 []
(List.map strlit ["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition addr_operand(e:exp 64):bool:=
match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=
match args with
| [a] => bool_decide(f=strlit "destroy_account")&&addr_operand a
| [a;_] => bool_decide(f=strlit "set_account")&&addr_operand a
| [_;a;_] => bool_decide(f=strlit "jset")&&addr_operand a
| _=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=
negb(journal_set_entry p)&&
match p with
| Seq a b=>framed addr a&&follows_addr a&&follows_addr b
| If _ a b=>follows_addr a&&follows_addr b
| Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b
| DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b
| Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args
| Call(Some(_,Some _))_ _|While _ _=>false
| _=>true
end.
Local Definition journal_descendants :=
match jset with
| DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b
| _=>false
end.
Local Example commit_key_checked:
forallb(excluded_entry journal_set_entry outside)(functions guestAst)=true /\
follows_addr commit=true /\follows_addr destroy=true /\follows_addr account=true /\
journal_set_entry jset=true /\journal_descendants=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_key_declarations:
FLOOKUP guest_table(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\
FLOOKUP guest_table(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\
FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque functions guest_table evaluate.
Local Strategy opaque [outside].

Local Lemma addr_operand_exact e:addr_operand e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[addr_operand].
intro E;apply bool_decide_spec in E;now subst.
Qed.

Local Lemma forwarded_binding {F}(s:state 64 F) f args body ls rt w:
code s=guest_table ->forwarded f args=true ->
has_word s addr w ->entry_call s f args body ls rt ->
(body=jset /\has_word(set_locals ls(dec_clock s))key w) \/
(follows_addr body=true /\has_word(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr (vs & Args & Lookup & Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;
apply addr_operand_exact in Arg;subst;
unfold has_word in Ptr;
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
- injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,(proj1 commit_key_declarations)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2 commit_key_checked)))|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s b)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj1(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2(proj2 commit_key_checked))))|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s a)as[tab|]in Args;[|discriminate Args].
destruct(eval s c)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj2(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
left;split;[reflexivity|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Local Definition key_flow {F} p(s:state 64 F)w:=
(p=jset /\has_word s key w) \/
(follows_addr p=true /\has_word s addr w) \/excludes_site journal_set_entry outside p=true.

Local Lemma address_flow_step {F} p(s:state 64 F)q u w:
code s=guest_table ->follows_addr p=true ->has_word s addr w ->
child_run p s q u ->key_flow q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;
apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold key_flow.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold has_word,set_var,upd_locals;cbn[set_locals locals];rewrite(slot_update_unequal _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame & _) & Next).
right;left;split;[exact Next|].
unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst [[tag [n h]]|]]|];try discriminate Check;
apply orb_true_iff in Check as [Outside|Forward].
all:try solve[right;right;eapply excluded_body;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(forwarded_binding _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside & _) & _).
right;right;eapply excluded_body;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_ & Keep) & Next).
right;left;split;[exact Next|].
unfold has_word,set_var,upd_locals;cbn[set_locals locals];rewrite(slot_update_unequal _ _ _ _ Keep);exact Ptr.
Qed.

Theorem modify_state_commit_journal_key {F}(en s:state 64 F)w:
code en=guest_table ->has_word en addr w ->reached commit en jset s ->has_word s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->key_flow p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(path_code _ _ Code _ _ Reach)as C.
destruct IH as[(-> & _)|[(Follow & Same)|Excluded]].
+ right;right.
assert(Desc:journal_descendants=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[journal_descendants function_body guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside & Suffix);inversion Step;subst;[|exact Suffix].
eapply excluded_body;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+ exact(address_flow_step p u q v w C Follow Same Step).
+ right;right;exact(exclusion_step _ _ (proj1 commit_key_checked) _ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_ & Key)|[(Bad & _)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End Qz18f2.

Module Qz18f3.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Theorem registered_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
commit_rows t tx fence /\reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap (Storage & hp & H & Account) Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec tab).
{ apply(creation_account_destination en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(registered_transaction_published_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop modified_account_spec tab key val v owns
Base Me Ren Member Strong Field (proj1 Q)(proj2 Q) T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
assert(Slots:forall i,i<=64 ->gas_cell fin tx i=gas_cell en tx i).
{ intros i Bound;unfold gas_cell;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(creation_set_keeps_storage en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren) Member
ltac:(discriminate) Field Me T K V Exec Empty (Slots 32 ltac:(lia))). }
split.
- change(commit_rows(state_frame t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(gas_cell fin tx 16=Word(table_address row));rewrite Slots by lia;congruence.
- split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz18f3.

Module Qz18f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz2f5 Qz942 Qz7e Qz5.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation move := (function_body guestFn_move_ether).

Definition transfer_table_bindings:=List.map strlit ["bs";"ts";"sk_buf";"journal";"journal_cap"].

Local Definition all_callees p:=call_closure 5000 [](Qz942.callees p).
Local Definition commit_names:=Eval vm_compute in all_callees commit.
Local Definition clear_names:=Eval vm_compute in all_callees clear_storage.
Local Definition move_names:=Eval vm_compute in all_callees move.

Local Definition preserve_binding p allowed key:=
forallb(Qz2f5.entry_ok key allowed)(functions guestAst) &&
keeps_key key allowed p.
Local Definition preserve_transfer_bindings p (names:list funname):=
forallb(preserve_binding p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.

Local Example transfer_bindings_checked:
preserve_transfer_bindings commit commit_names=true /\
preserve_transfer_bindings clear_storage clear_names=true /\
preserve_transfer_bindings move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table commit_names clear_names move_names.
Local Opaque functions keeps_key Qz2f5.entry_ok forallb.

Local Lemma checked_transfer_binding {F}(en s:state 64 F)root site names key:
preserve_transfer_bindings root names=true ->code en=guest_table ->reached root en site s ->
List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold preserve_transfer_bindings in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.

Theorem transfer_table_bindings_at_reached {F}(en s:state 64 F)root site:
(root=commit \/root=clear_storage \/root=move) ->
code en=guest_table ->reached root en site s ->
forall key,List.In key transfer_table_bindings ->
FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C & D & M).
destruct Scope as[->|[->| ->]].
- exact(checked_transfer_binding en s commit site commit_names key C Code Visit Key).
- exact(checked_transfer_binding en s clear_storage site clear_names key D Code Visit Key).
- exact(checked_transfer_binding en s move site move_names key M Code Visit Key).
Qed.
End Qz18f4.

Module Qz18f5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3a5 Qzd88 Qzd87 Qz3a4 Qz4d6 Qz4b8 Qz4d5 Qzdcf Qz1000 Qz1558 Qz9d3 Qz4d2 Qz4be Qz191 Qz2a0 Qzca Qz1a2 Qz1c8 Qz162 Qzde9 Qz13e7 Qzd95 Qz9ff Qz2a3 Qz131 Qz6d3 Qzdb Qz797 Qz1 Qz2ff Qz46 Qz5f Qz4b Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz18a8 Qz18a9 Qzf0b Qz1757 Qzd68.

Import Qz155a Qz3a4 Qzdfd Qz155b Qz67b Qzd77 Qzd6b Qz1551 Qzd62 Qz155e ProtectedGlobal Qz2f5 Qz2a5 Qz162 Qz4b Qz1 Qz46 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1553 Qzf0b Qz1552 Qz155f.
Import Qz18a3 Qz4cf Qz2b2.

Example collision_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)collision_stores)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem collision_keeps_registered_packet {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->has_word s(strlit "out")packet ->
empty_word s ->w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->
evaluate(collision_stores,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_registered_packet t bs pl rows n bo arr tx log buf ws dir floor packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) collision_stores (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align (conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(packet_edits_keep_registration s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qz18f5.

Module Qz18f6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import Qz3a5 Qzd88 Qzd87 Qz3a4 Qz4d6 Qz4b8 Qz4d5 Qzdcf Qz1000 Qz1558 Qz9d3 Qz4d2 Qz4be Qz191 Qz2a0 Qzca Qz1a2 Qz1c8 Qz162 Qzde9 Qz13e7 Qzd95 Qz9ff Qz2a3 Qz131 Qz6d3 Qzdb Qz797 Qz1 Qz2ff Qz46 Qz5f Qz4b Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz2f9 Qz514 Qz4cf Qz2b2 Qz3c Qz63 Qz34b Qz6d6 Qz3a3 Qz52 Qza1.

Local Opaque collision_guard create_branch collision_stores route_site frame_results guestAst.
Lemma selected_if_run {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->
evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.

Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:has_word s(strlit "out")packet.

Theorem creation_branch_layout_between_calls (Q:state 64 F->Prop) t r:
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
evaluate(create_branch,s)=(r,t) ->finishes r ->P s ->
(forall ls rt mid val,let en:=set_locals ls(dec_clock s)in
Qz7e.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch s (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->P en ->P mid /\Q mid /\empty_word mid) ->
(forall en mid val,reached create_branch s (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->(forall ptr,has_word s(strlit "msg")ptr ->has_word en(strlit "msg")ptr) ->Q en ->P en ->P mid) ->
(forall en mid val,reached create_branch s collision_stores en ->has_word en(strlit "out")packet ->
empty_word en ->evaluate(collision_stores,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->
P t /\(r=None ->has_word t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If collision_guard collision_stores Skip)creation_call)in *.
assert(Split:exists vs pc ls rt val mid last,
extra.OPT_MMAP(eval s)deploy_arguments=Some vs /\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\
evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=leave_local s last(strlit "dep")).
{ destruct Good as[->|(v & ->)];[exact(normal_bind _ _ _ _ _ _ _ Run)|exact(returned_bind_state _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs & pc & ls & rt & val & mid & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in *.
assert(Clock:clock s<>0 /\shape_of val=One /\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v & ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_ && _)%bool eqn:B in Run.
+ apply andb_true_iff in B as(A & B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+ destruct Good as[->|(v & ->)];discriminate Run. }
destruct Clock as(Tick & Sh & Shape).
assert(Enter:Qz7e.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt)
by(exists vs;auto).
assert(At:reached create_branch s (function_body guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time (Frame s en eq_refl Initial))as(Ok & Between & Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:has_word after(strlit "out")packet)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If collision_guard collision_stores Skip)after)
by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If collision_guard collision_stores Skip).
assert(Guard:exists w,eval after collision_guard=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after collision_guard)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v & ->)];discriminate Tail. }
destruct Guard as(w & G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then collision_stores else Skip,after))
by(exact(selected_if_run after collision_guard w collision_stores Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s collision_stores after)
by(pose proof(branch_run collision_guard collision_stores Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(collision_stores,after))as[[res|]z]eqn:Writes.
+ injection Tail as <- <-;destruct Good as[Bad|(v & E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z (leave_local s z(strlit "dep")) eq_refl (Collision after z v Here Oa Empty Writes Pa))|discriminate].
+ exfalso;exact(ends_path_sound collision_stores eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v & ->)];[|exfalso;exact(falls_through_sound creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(assignment_call _ _ _ _ _ Tail)as(args & b & env & sh & value & z & A & L & B & ->).
assert(D:FLOOKUP guest_table(strlit "process_create_message")=Some([(strlit "msg",One)],(function_body guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M Call)) D L)as ->.
set(child:=set_locals env(dec_clock after))in *.
assert(Here:reached create_branch s (function_body guestFn_process_create_message)child)
by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(assigned_call_clock _ _ _ _ _ Tail)))]).
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,has_word s(strlit "msg")ptr ->has_word child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:has_word after(strlit "msg")ptr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(path_code _ _ (proj1 M) _ _ Call)in Lookup.
destruct(Qz2f9.unary_entry_value _ _ _ _ _ _ _ _ D Lookup)as(m & -> & ChildLocal & _).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold has_word in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z (leave_local s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep")) eq_refl (Create child z value Here B End ChildMsg (FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply leave_word;[discriminate|];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.







End Creation.

Lemma creation_selection {F}(s t:state 64 F)msg rv:
has_word s(strlit "msg")msg ->gas_cell s msg 24=Word(n2w 0) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->eval s route_guard=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 wrapper_route),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as <-.
rewrite Cell in Read;injection Read as <-;exact(eq_sym G).
Qed.

Theorem creation_route_layout {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):
mapped s ->has_word s(strlit "out")packet ->has_word s(strlit "msg")msg ->gas_cell s msg 24=Word(n2w 0) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->P s ->
(forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->
P mid /\(r=None ->has_word mid(strlit "out")packet)) ->
(forall post,reached route_site s frame_results post ->evaluate(frame_results,post)=(Some(panSem.Return rv),t) ->
has_word post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(creation_selection s t msg rv Msg Zero Run)as Guard.
set(sel:=If route_guard create_branch process_call).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 wrapper_route)in Whole;change(evaluate(Seq sel frame_results,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl (or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached route_site s frame_results mid)by(rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl (or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live & O).
exact(Results mid At Whole (O eq_refl) Live).
Qed.
End Qz18f6.

Module Qz18f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz1d Qz19d Qz1a3 Qz50 Qz1 Qz3a5 Qz249 Qz1740 Qz18b8 Qz18bb Qz18bc Qzd6b Qzf0b Qzd77 Qzd68 Qz4b8 Qz4d6 Qzd62 Qz156d Qz1551 Qz1757 Qz1552 Qz1599 Qzd5c Qzd63 Qzd54 Qzd64 Qz39b Qzde9 Qz162 Qz7e Qz9ec Qzd57 Qzdb Qz184e Qz173e Qzcef Qz2a3 Qz14f7.
Import Qz1822 Qz46 Qz6b7 Qz9ff Qz22 Qz19b.
Import Qz17 Qz2ff Qz1a2 Qz4b Qz630.
Import Qz18bd Qz18a9.
Import Qz3 Qz18be Qz18f5 Qz18f6 Qz514 Qz4cf Qz18a3 Qz2f0 Qz2b2 Qz3a4 Qz3a3 Qz6d6 Qz4be Qz1559 Qzd88.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).


Definition creation_child_layouts_between msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
((child=function_body guestFn_account_deployable /\seed en packet stop) \/ (child=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached Qz1d.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->(child=function_body guestFn_account_deployable ->bridge mid packet stop) /\registered mid /\forall a,watch a ->memory mid a=memory en a.










Theorem creation_route_between_children msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,state_frame t=state_frame s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->empty_word start ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_child_layouts_between msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1d.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,Qz7e.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route)) packet stop) ->
registered route ->registered last /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & W);split;[exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz1d.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=function_body guestFn_account_deployable /\seed en packet stop) \/(p=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=function_body guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T (Reg & W).
destruct(Calls en mid p v packet stop Kind
ltac:(destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))))
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg)as(Next & R & K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out (fun s=>bridge s packet stop) mid r (fun u v=>FrameBridge u v packet stop) Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v (or_introl(conj eq_refl (Seed ls rt Enter))) To Ex ltac:(lia) Live)as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(global_word_after _ en z _ (strlit "evm_empty")
(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Outer To) Empty) Ex).
+ intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v (or_intror(conj eq_refl(conj(Name msg Msg)Next))) To Ex ltac:(lia) Live)).
+ intros en z v To Output E Ex ((Tables & Catalog) & W).
destruct(collision_keeps_registered_packet en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output ((Tables & Catalog) & W).
destruct(wrapper_results_keep_registered_packet post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl)) ltac:(lia)
(path_mapped _ _ _ _ Mr To) Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.









End Creation.
End Qz18f7.

Module Qz18f8.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.
Import Qz99a Qzd59 Qz2f5 Qzd5c Qz156d Qz18be Qz18bb Qz173e Qz9ec Qzd57 Qz18f7 Qz4d0.
Definition creation_journal_names {F}(s:state 64 F)log:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Definition creation_journal_bounds (bs tx log bo arr:word64) floor:=
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\
w2n arr+128<=w2n tx /\w2n arr+128<=floor.

Lemma wrapper_creation_journal {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:
transaction_request_invariant bo arr pl rows n bs(fun x=>x=ws)s ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->
creation_journal_names s log /\creation_journal_bounds bs tx log bo arr floor.
Proof.
intros(_ & All)(_ & _ & _ & _ & Geo & Sk & J & _).
destruct(All ws eq_refl)as(_ & idxJ & _);destruct idxJ as(idx & hp & key & j & owner & tab & _ & Key & Log & Cap & _ & After & End & Gap & _).
rewrite Sk in Key;injection Key as <-;rewrite J in Log;injection Log as <-.
destruct Geo as[Buf [BsLo Tail] KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold creation_journal_bounds;repeat split;lia].
Qed.

Definition journal_code(p:prog 64):=keeps_key(strlit "journal")after_init_name p=true /\
keeps_key(strlit "journal_cap")after_init_name p=true.

Lemma creation_journal_reached {F} p(s:state 64 F)q t log:
code s=guest_table ->journal_code p ->reached p s q t ->
creation_journal_names s log ->creation_journal_names t log.
Proof.
intros C (J & Cap) At (Name & Limit);split.
- rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ C J At));exact Name.
- rewrite(proj2(reached_keeps_key _ _ (proj2(proj2 journal_globals_fixed)) _ _ _ _ C Cap At));exact Limit.
Qed.
Lemma creation_journal_run {F} p(s t:state 64 F)r log:
code s=guest_table ->journal_code p ->evaluate(p,s)=(r,t) ->
creation_journal_names s log ->creation_journal_names t log.
Proof.
intros C (J & Cap) Ev (Name & Limit);split.
- rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed))(p,s) C J _ _ Ev);exact Name.
- rewrite(run_keeps_key _ _ (proj2(proj2 journal_globals_fixed))(p,s) C Cap _ _ Ev);exact Limit.
Qed.
End Qz18f8.

Module Qz18f9.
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
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev /\active_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Import Qz13e9 Qz13e8 Qzef9 Qz1552 Qzf0b Qzd62.
Theorem stack_dispatch_catalog_footprint {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=dispatch_entry s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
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
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Qz18f9.

Module Qz18fa.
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
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qz13e9 Qz13e8 Qzef9 Qz13f9.
Lemma heap_dispatch_frame_catalog {F}(s t:state 64 F)ev rec hp op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=dispatch_entry s op)in *.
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
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n heap_limit)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Theorem push_frame_catalog_footprint {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(heap_dispatch_frame_catalog s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(push_dispatch_catalog b (dispatch_entry s(n2w b)) z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Qz18fa.

Module Qz18fb.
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
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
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
End Qz18fb.

Module Qz18fc.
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
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
Import Qz18fb Qzf34 Qz466 Qzf2e Qz464.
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
refine(framed_invariant_check root s P Move _ _ _ _ M root Qzf34.calldata_load_checked s r t
(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+ unfold ProofBatch0057.Qzf34.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:heap_ptr_at x hp)by(unfold heap_ptr_at;rewrite(proj1(proj2 L)) by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(Qzf34.calldata_suffix_exits x z E)].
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
End Qz18fc.

Module Qz18fd.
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
Import extra.
Import Qz17 Qz1d Qz45b Qz51.
Import Qz13fe Qzf30 Qz13fb Qz13fd Qzef9 Qz13e8 Qz126.
Import Qz18fc Qz13ff Qz18fa Qzf31 Qz4b Qz162.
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
End Qz18fd.

Module Qz18fe.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481 Qz482 Qz484 Qz2be Qz2bc Qz151 Qz47f Qzdb.
Import Qz485 Qz486.
Import asm.
Import Qz487 Qz47c Qz1 Qz3e Qzd8 Qz44a.
Import Qz7f Qz152 Qzda Qz50 Qz45b Qz4c.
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
End Qz18fe.

Module Qz18ff.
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
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159 Qz152 Qz2e4.
Import Qz13d4 Qz13c2 Qz1218 Qz1219 Qz39b Qzef9.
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
End Qz18ff.
