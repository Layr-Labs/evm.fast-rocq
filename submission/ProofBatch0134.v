From Candidate Require Import ProofBatch0114 ProofBatch0133 ProofBatch0130 ProofBatch0104 ProofBatch0125 ProofBatch0047 ProofBatch0051 ProofBatch0112 ProofBatch0004 ProofBatch0111 ProofBatch0068 ProofBatch0129 ProofBatch0076 ProofBatch0057 ProofBatch0054 ProofBatch0084 ProofBatch0103 ProofBatch0021 ProofBatch0066 ProofBatch0053 ProofBatch0000 ProofBatch0071 ProofBatch0073 ProofBatch0034 ProofBatch0061 ProofBatch0078 ProofBatch0079 ProofBatch0063 ProofBatch0055 ProofBatch0046 ProofBatch0042 ProofBatch0014 ProofBatch0065 ProofBatch0005 ProofBatch0119 ProofBatch0124 ProofBatch0043 ProofBatch0093 ProofBatch0070 ProofBatch0013 ProofBatch0062 ProofBatch0075 ProofBatch0018 ProofBatch0015 ProofBatch0001 ProofBatch0009 ProofBatch0069 ProofBatch0067 ProofBatch0074 ProofBatch0016 ProofBatch0088 ProofBatch0038 ProofBatch0072 ProofBatch0044 ProofBatch0052 ProofBatch0030 ProofBatch0023 ProofBatch0077 ProofBatch0128 ProofBatch0132 ProofBatch0003 ProofBatch0120 ProofBatch0123 ProofBatch0118 ProofBatch0105 ProofBatch0024 ProofBatch0045 ProofBatch0022 ProofBatch0060 ProofBatch0087 ProofBatch0026 ProofBatch0089 ProofBatch0092 ProofBatch0006 ProofBatch0058 ProofBatch0037 ProofBatch0059 ProofBatch0036 ProofBatch0080 ProofBatch0091 ProofBatch0056 ProofBatch0012 ProofBatch0029 ProofBatch0033 ProofBatch0027 ProofBatch0083 ProofBatch0082 ProofBatch0081 ProofBatch0011 ProofBatch0020 ProofBatch0035 ProofBatch0064 ProofBatch0094 ProofBatch0098 ProofBatch0095 ProofBatch0099 ProofBatch0126 ProofBatch0086 ProofBatch0127 ProofBatch0085 ProofBatch0039 ProofBatch0116 ProofBatch0007 ProofBatch0019 ProofBatch0107 ProofBatch0102 ProofBatch0101 ProofBatch0025 ProofBatch0108 ProofBatch0097 ProofBatch0041 ProofBatch0100 ProofBatch0106 ProofBatch0131 ProofBatch0110 ProofBatch0096 ProofBatch0121 ProofBatch0122.
From InitE.Guest Require HostMemory Ast.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.

Module Qz3580.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qz357c Qz357f Qz3566.

Definition scan_without_index_origin (b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\

account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .


(* The stored index can be added to the reservation set after the other
   writers have been classified. Every segment is an old reservation,
   and even the last relocated array precedes the new packet. *)
Theorem reserve_saved_index (sys before b:S) p bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->w2n tx<=w2n packet ->
scan_without_index_origin b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP Code Site Frame Through Saved Low (X & P & W & A & Work & Scan).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
destruct(storage_at_builder sys before b p bs tx arr oldX msg fence first owns HP Code Site Frame Through Saved (proj1 Scan))
as(Origin & Covered).
set(Y:=fun c k=> X c k \/exists h ix,heap_ptr_at b h /\
FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready b h ix /\instance_segments ix c k).
exists Y;refine(conj P(conj W(conj A(conj Origin(conj _ (conj _ _)))))).
- intros h ix H N R c k Part;right;exists h,ix;auto.
- destruct Work as((Block & Mark) & Buf & Prefix & Index & Look).
refine(conj(conj(or_introl Block) _)(conj(or_introl Buf)(conj(or_introl Prefix)(conj _ _)))).
+ intros h r H R Name c k Part;left;exact(Mark h r H R Name c k Part).
+ intros h r H R Name c k Part;left;exact(Index h r H R Name c k Part).
+ intros h old fresh warm H Bl Tr Msg Group a Cell.
destruct(Look h old fresh warm H Bl Tr Msg Group a Cell)as(c & k & J & Word).
exists c,k;exact(conj(or_introl J)Word).
- destruct Scan as(Runtime & top & parts & records & zones & old & fresh & index & H & B & C & D & E & F1 & G & I & J & K & L & M & N1 & O & Q & T & U &
(Heat & Reserve & Named) & IX).
split;[exact Runtime|exists top,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[refine(conj Heat(conj _ Named))|exact IX].
intros c k [Part|(h & ix & Ptr & Name & Ready & Part)];[exact(Reserve c k Part)|].
pose proof(Covered h ix Ptr Name Ready c k Part)as Old.
destruct(Origin h ix Ptr Name Ready)as(h0 & Start & _ & Base & _ & Wide & Live).
unfold heap_ptr_at in HP,Start,H,Ptr;rewrite HP in Start;injection Start as <-.
rewrite H in Ptr;injection Ptr as <-.
pose proof(table_contents_segments sys tx _ _ _ _ Live Base Wide c k Part)as(Beg & Size & End).
split;[exact Beg|split;[exact Size|split;[exact(proj2(instance_span b top ix c k Ready Part))|]]].
split;[left;lia|right;exists c,k;auto using N.le_refl].
Qed.
End Qz3580.

Module Qz3581.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz9a8 Qz1564 Qzd Qz1ef8 Qzb Qz1e Qz174d Qz1578 Qz317b Qz3169 Qzf Qz2a34 Qza12 Qza01 Qz166b Qz1a0 Qz118b Qz145a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1569 Qzf20 Qz1a57 Qz1a40 Qz1a37 Qz19cd Qz13fc Qz1a4a Qz1a4f Qz1a56 Qz2bab Qzf0f Qz357f Qz3575.

(* The old block rows can move during the call. The newer transaction
   rows begin above every saved storage segment. *)
Lemma protect_reentered_index (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ix:
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
88<=w2n bs ->account_snapshot sys b bs tx ->transaction_fields_after_record b tx ->
target_clear sys bs tx arr ix ->w2n arr+128<=w2n(table_address ix) ->
apart_from(fun p len=>p=buf /\len=64)ix ->
(forall h q,heap_ptr_at b h ->FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address q)) ->
instance_ready b h q ->q=ix) ->
storage_index_protected b bs tx buf arr.
Proof.
intros (_ & top & os & rs & zs & old0 & fresh0 & index & Ptr & _ & Rows & _ & _ & Strong & _)
Small Snap Fields (Span & _ & _ & Block) Low Buf Unique hp old fresh q H Bl Tr Ready Name R.
specialize(Unique hp q H Name R);subst q.
refine(conj Low(conj _ Buf)).
intros p len c k [(-> & ->)|[(-> & ->)|(r & I & Part)]] Seg.
- left;specialize(Span c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
- right;specialize(Span c k Seg);lia.
- apply in_app_or in I as[J|J].
+ assert(Old:forall r,List.In r old0 ->instance_ready b top r)
by(intros a A;exact(Strong a(in_or_app _ _ _(or_introl A))(or_introl A))).
pose proof(reusable_bound_rows_agree b hp top bs _ _ _ Bl Rows
(fun a A=>Ready a(in_or_app _ _ _(or_introl A)))
(fun a A=>fresh_instance_is_reusable b top a (Old a A)))as Eq;subst old.
exact(Block b Snap top old0 Rows Old r J p len c k Part Seg).
+ destruct(forall2_in_right _ _ _ _ Tr J)as(spec & Member & (_ & Slot) & _).
pose proof(Fields spec (table_address r) Member Slot).
pose proof(reusable_segment_above_address b hp r p len
(Ready r(in_or_app _ _ _(or_intror J)))Part).
specialize(Span c k Seg);right;lia.
Qed.
End Qz3581.

Module Qz3582.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz14fc Qz14fd Qz14d4 Qz143d Qz81f Qz818 Qz1c0 Qz5be Qz1b6 Qz81e Qz1bd Qz1a0 Qz819 Qz13f3 Qz96 Qz12c Qzb Qz81b Qz1446.

Open Scope N_scope.


Import Qz1565 Qz3578 Qz357d Qz3575 Qz3576 Qz3569 Qz2b8e Qz2bc2 Qz2b83 Qz166b Qz2b82 Qz1a22 Qz1665 Qz1661 Qz19e8 Qzc42 Qz13fc Qz1445 Qza0c Qza12 Qzf Qza0 Qz317a.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz357e Qz1a3c Qz1505 Qz1509 Qz1a43 Qz1a4a.

Definition away_index ix (b:word 64) len :=
forall c k,instance_segments ix c k ->segment_apart b len c k.

(* Freeze the directory and its live list allocations against the saved
   storage index. This property can be transported by the same driver
   as the private registry read bound. *)
End Qz3582.

Module Qz3583.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qzf0f Qz145a Qz18bb Qz176e Qz2b82 Qz3582 Qz257 Qz1a4a Qz1684.

(* Read back the account-index header below the transaction. This
   argument needs no equality between the heaps at the two sites. *)
Theorem published_account_area (sys x tailfin before b:S) p site bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first owns area:
code sys=guest_table ->reached body sys p before ->reached body sys site x ->
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) ->
history_reads_within x dir (bounded_reads area tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
forall hp ac,heap_ptr_at b hp ->FLOOKUP(globals b)(builder_index_name false)=Some(ValWord(table_address ac)) ->
instance_ready b hp ac ->forall c k,instance_segments ac c k ->area c k.
Proof.
intros C At Visit (_ & h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & N & _ & _ & R & _)
(top & ps & rs & zs & (Ptr & _) & _ & Read & _) Past (_ & _ & _ & Write & _) Frame Low Fit hp ac HP Name Ready.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct system_account_index_name as(Closed & Check).
assert(Key:FLOOKUP(globals b)(builder_index_name false)=FLOOKUP(globals x)(builder_index_name false)).
{ rewrite (f_equal (@globals 64 HostMemory.HostMemory)Frame:globals b=globals before).
exact(eq_trans(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Check At))
(eq_sym(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Check Visit)))). }
rewrite Key,N in Name;injection Name as Same.
specialize(Read index N R).
assert(Word:forall i,i<=80 ->gas_cell b (table_address index)i=gas_cell x (table_address index)i).
{ intros i Bound;unfold gas_cell.
assert(Seg:instance_segments index (table_address index) 88)by(left;auto).
pose proof(proj1(Read _ _ Seg))as End.
pose proof(proj1 R)as Base;change(2701131776<=w2n(table_address index))in Base.
rewrite(f_equal(fun z=>memory z ((table_address index+n2w i)%w))Frame :
memory b ((table_address index+n2w i)%w)=memory before ((table_address index+n2w i)%w)).
rewrite Write.
- apply(Past (table_address index) 88 _ ltac:(lia) ltac:(lia) End).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia. }
assert(Eq:read_table_instance b (table_address index)=index).
{ rewrite <-(read_reusable_instance x h index (fresh_instance_is_reusable x h index R))at 2.
unfold read_table_instance,read_table_word;now rewrite !Word by lia. }
rewrite Same,(read_reusable_instance b hp ac (fresh_instance_is_reusable b hp ac Ready)) in Eq;subst ac.
intros c k Sg;exact(proj2(Read c k Sg)).
Qed.
End Qz3583.

Module Qz3584.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qz357c Qz357f Qz3566.

Import Qz3580 Qz3581 Qz3582 Qz3583 Qz18bb Qzf0f Qz145a.

Definition scan_local_inputs (b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
message_warm_order b msg /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .



Theorem current_from_saved_storage (sys x tailfin before b:S) p site bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX ext:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->reached body sys site x ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet (w2n stop-w2n packet) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
account_snapshot sys b bs tx ->transaction_fields_after_record b tx ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys tx ix ->apart_from(fun c len=>c=buf /\len=64)ix /\
history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx))) ->
scan_local_inputs b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index (X & Warm & Work & Scan).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
refine(reserve_saved_index sys before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
HP C At Frame Through Saved Low _).
pose proof(proj1(storage_at_builder sys before b p bs tx arr oldX msg fence first owns HP C At Frame Through Saved (proj1 Scan)))as Origin.
destruct Saved as(ix & Name & Size & R & Clear & Floor & _).
destruct(Index ix Name R)as(Buf & Seed).
assert(Unique:forall h q,heap_ptr_at b h ->FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address q)) ->
instance_ready b h q ->q=ix).
{ intros h q Ptr Key Live;destruct(Origin h q Ptr Key Live)as(top & _ & N & I).
rewrite Name in N;injection N as Same.
exact(reusable_address_unique sys top tx q ix (fresh_instance_is_reusable sys top q I)
(fresh_instance_is_reusable sys tx ix R)(eq_sym Same)). }
exists X;refine(conj _ (conj Warm(conj _ (conj Work Scan)))).
- exact(protect_reentered_index sys b bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ ix
Scan Small Snap Fields Clear Floor Buf Unique).
- intros h ac st Ptr Ac St Live Ready.
specialize(Unique h st Ptr St Ready);subst st.
intros c k d len Part Seg.
exact(published_account_area sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
ext (away_index ix) C At Visit Reg (Reads _ Seed) Past Publish Frame Low Fit h ac Ptr Ac Live c k Part d len Seg).
Qed.
End Qz3584.

Module Qz3585.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qz3582 Qz3583 Qz357f Qz2bab Qz2ba6 Qz1a4b Qz1a37 Qz2b83 Qzf0f Qz145a.

(* The previous scan is the common source for both index identities.
   Use its actual catalog when seeding the driver, since the predicate
   describing the protected regions need not be unique. *)
End Qz3585.

Module Qz3586.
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

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qzf20.
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz176f Qz1210.
Import Qzd8d.
Import Qz1765 Qz14d5 Qz14fc Qz14ce Qz143e Qz1566 Qz1767.
Import Qz81b Qz1c0 Qz143d Qz7da Qz14d3 Qz7f3 Qz81c.
Import Qza12 Qz3582 Qza0c Qz81e.

Lemma index_with_peer_regions {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop) ix:
(forall p n,directory_table_piece s hp tab size stride parts p n ->away_index ix p n) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (fun c k=>parts c k \/instance_segments ix c k)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (fun c k=>parts c k \/instance_segments ix c k)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|Part];[exact(Apart q n Q)|].
assert(Flip:forall p m,table_segment tab ks ns ord cap stride p m ->segment_apart q n p m).
{ intros p m Piece;destruct(Ceiling p m (ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart Piece)))))))))) q n Part);[now right|now left]. }
unfold table_outside_segment;repeat split;apply Flip;unfold table_segment;auto 8. }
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


Lemma directory_with_peer {F}(s:state 64 F)hp tab parts records zones ix:
catalog_directory s hp tab parts records zones ->
instance_ready s hp ix ->
(forall p n,directory_table_piece s hp tab 20 24 parts p n ->away_index ix p n) ->
catalog_directory s hp tab (fun c k=>parts c k \/instance_segments ix c k) records zones.
Proof.
intros(H & Name & Base & Bounds & Index & Lists) (Lo & _ & Wide & Live) Reads.
split;[exact H|split;[exact Name|split;[exact Base|split]]].
- intros q n [Q|Part];[exact(Bounds q n Q)|].
exact(table_contents_segments s hp _ _ _ _ Live Lo Wide q n Part).
- split;[exact(index_with_peer_regions s hp tab 20 24 parts records ix Reads Index)|].
refine(catalog_frame s s hp hp parts _ records zones Lists (N.le_refl _) _ (fun q n Q=>or_introl Q) _).
+ intros q n Q;exact(proj2(proj2(Bounds q n Q))).
+ intros q n x Q Cell;reflexivity.
Qed.
End Qz3586.

Module Qz3587.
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
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz1773 Qz1770 Qz176f Qz1210 Qzd8d.
Import Qzd7d.
Import Qz197e.
Import Qz176e.


Import Qz19cd Qz3577 Qz2b82 Qz143d Qz3578 Qz1505 Qz14ff Qz1564 Qz1509 Qz1a3c Qz1445 Qz14d4 Qz13fc.

Import Qz3582 Qz3586 Qz14fc.
Lemma register_scan_peer {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra:word 64 -> Prop) more (others:word 64->Prop) top ix:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp _ _ _=>extra hp) ->
heap_ptr_at s top ->builder_index s top dir 20 24 more (fun _ ad=>others ad) ->
resident_reads s others (away_index ix) ->
(forall ad,others ad ->away_index ix ad 40) ->
(forall ps c k,directory_table_piece s top dir 20 24 ps c k ->away_index ix c k) ->
instance_ready s top ix ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>extra hp /\catalog_instance s hp parts records zones ix).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX) Hp Alt Reads Ad Pieces At.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
set(area:=away_index ix);set(extended:=fun p k=>parts p k \/instance_segments ix p k).
set(rs:=fun ad=>records ad /\others ad);set(zs:=shared_zones zones area).
assert(P:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region extended rs zs b k).
{ intros b k (Cov & Rec & Z);split;[|split].
- destruct Cov as(p & n0 & Q & Low0 & High);exists p,n0;exact(conj(or_introl Q)(conj Low0 High)).
- intros ad [A _];exact(Rec ad A).
- intros ad j p len [A _] [(q & m & Q & L & U) _].
specialize(Z ad j q m A Q);unfold segment_apart in *;lia. }
assert(Table:forall r,catalog_separates_table parts records zones r ->catalog_separates_table extended rs zs r).
{ intros r R b k K;exact(P b k (R b k K)). }
split;[exact T|exists top,extended,rs,zs,old,fresh,index].
split;[exact Hp|split].
- refine(directory_with_peer s top dir parts rs zs ix _ At (Pieces parts));apply shared_catalog.
+ exact(scan_records_meet s top dir parts records zones more others Dir Alt).
+ intros ad [_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r (Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad [R _];exact(A ad R).
* intros ad j b k [R _] [(q & m & Q & B & U) _];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split.
2:{ refine(conj E(conj At _)).
intros c len Seg;split;[exists c,len;split;[now right|lia]|split].
- intros ad [_ A];exact(Ad ad A c len Seg).
- intros ad j p k _ [_ (q & m & Q & L & U)].
specialize(Q c len Seg);unfold segment_apart in *;lia. }
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End Qz3587.

Module Qz3588.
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
Import Qz1569 Qz1507 Qz1565.
Import Qz156a Qz176d Qz14eb Qz1446.
Import Qz1773 Qz1770 Qz176f Qz1210 Qzd8d.
Import Qzd7d.
Import Qz197e.
Import Qz176e.


Import Qz19cd Qz3577 Qz2b82 Qz143d Qz3578 Qz1505 Qz14ff Qz1564 Qz1509 Qz1a3c Qz1445 Qz14d4 Qz13fc.


Import Qz3579 Qz357a Qz2b8e Qz2bc2 Qz316f Qz3353 Qz356a Qz1534.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3582 Qz3587 Qz1565 Qz14fc Qz14fd.

Theorem register_published_peer (x tailfin before b:S) dir ix tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns (extra:word 64->Prop):
history_reads_within x dir (bounded_reads (away_index ix) tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
(forall h,heap_ptr_at b h ->instance_ready b h ix) ->
let bytes:=w2n stop-w2n packet in
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp _ _ _=>extra hp) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>extra hp /\catalog_instance b hp parts records zones ix).
Proof.
intros Area Past Pub Frame Low Fit Ready bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(published_resident_index x tailfin before b dir (away_index ix) tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Area Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(register_scan_peer b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra
parts _ hp ix Scan H Alt Lists Ad _ (Ready hp H)).
intros more c k Piece.
destruct Area as(top & ps & rs & zs & D & Read & _).
destruct Pub as(_ & _ & _ & Write & _).
assert(Keep:forall p n,directory_read_piece x top dir ps rs zs p n ->
forall a,contained_word p n a ->memory b a=memory x a).
{ intros p width P a W;destruct(directory_piece_bounds x top dir ps rs zs D p width P)as(L & N & _).
pose proof(proj1(Read p width P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p width a L N U W)|].
intros i Off ->;unfold contained_word in W;rewrite frame_slot_offset in W by(pose proof(w2n_lt stop);lia);lia. }
exact(proj2(Read c k (directory_read_piece_origin x b top hp dir ps more rs zs D Keep c k (or_introl Piece)))).
Qed.
End Qz3588.

Module Qz3589.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz3570 Qz2bac Qz317b Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qz357c Qz357f Qz3566.

Import Qz3580 Qz3581 Qz3582 Qz3583 Qz18bb Qzf0f Qz145a.

Import Qz3584 Qz3588 Qz3352 Qz3307 Qz2bb0 Qz32f8 Qz2b8d Qz176e Qz1a3a Qz1773 Qz1684.

Definition local_workspace (b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
message_warm_order b msg /\
registered_heap b bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet (w2n stop-w2n packet) /\
exists X,account_scan_workspace b bs tx buf arr msg owns X /\
forall top,heap_ptr_at b top ->registry_reservations oldX X hp0 top packet.

Theorem register_local_workspace (sys x tailfin before b:S) p bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX:
code sys=guest_table ->reached body sys p before ->state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
history_scan_limits before dir tx ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys tx ix ->apart_from(fun c len=>c=buf /\len=64)ix /\
history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx))) ->
local_workspace b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
scan_local_inputs b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros Code Site Frame Through (ix & Name & Size & Ready & Clear & Floor & Covered)
Room Fit Past Pub Limits Steps Seed (Warm & (Tables & Packet) & X & Work & Reserve).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop).
set(bytes:=w2n stop-w2n packet).
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & _ & Tx & Fm & After & Bound & _).
destruct(history_limits_frame before b dir tx Frame Limits)as(Reads & h & ps & rs & zs & D & End).
pose proof(history_catalog_meet b bs pl rows n bo arr tx log buf cell dir floor packet bytes (w2n tx) (w2n fence)
Packet Reads ltac:(lia))as Together.
assert(Gap:history_zone_gap b dir fence (dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j q len R Z;specialize(End ad j q len R Z);pose proof(w2n_lt q);unfold segment_apart in *;lia. }
destruct(register_scan_from_warm_order b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
Tables (or_intror(conj eq_refl eq_refl)) ltac:(lia)
(history_bounded_scan b bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)
(proj1 Warm)(proj2 Warm))
as(Rt & hp & parts & records & zones & old & fresh & index & H & B & C & T & E & F1 & G & I & J & K & L & M & N1 & O & Q & U & V & Heat & IX).
assert(Key:FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix))).
{ change(FLOOKUP(globals(state_frame b))(builder_index_name true)=Some(ValWord(table_address ix))).
rewrite Frame;exact(eq_trans(proj1(system_reached_builder_globals sys before p Code Site)) Name). }
assert(Live:forall u,heap_ptr_at b u ->instance_ready b u ix).
{ intros u Eq;unfold heap_ptr_at in Eq;rewrite Ptr in Eq;injection Eq as <-.
pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame sys b tx top _ _ _ (table_lanes ix) _
Contents ltac:(lia) Width eq_refl (eq_trans(f_equal(fun z=>memaddrs z)Frame)(reached_domain _ _ _ _ Site))
(eq_trans(f_equal(fun z=>be z)Frame)(reached_be _ _ _ _ Site)) _)))).
intros c len a Part Cell;pose proof(proj1(instance_span sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Through ix Clear c len Part ltac:(lia) a Cell)). }
assert(Scan:registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun u _ _ _=>registry_reservations oldX X hp0 u packet)).
{ split;[exact Rt|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);exact(conj(conj Heat(Reserve hp H))IX). }
destruct(register_published_peer x tailfin before b dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns
(fun u=>registry_reservations oldX X hp0 u packet) (Steps _ (proj2(Seed ix Name Ready))) Past Pub Frame ltac:(lia) Fit Live Scan)
as(_ & u & parts' & records' & zones' & old' & fresh' & index' & H' & B' & C' & T' & E' & F1' & G' & I' & J' & K' & L' & M' & N1' & O' & Q' & U' & V' & (Heat' & Res & Cat) & IX').
exists X;refine(conj Warm(conj Work(conj Rt _))).
exists u,parts',records',zones',old',fresh',index'.
do 17(split;[assumption|]);split;[refine(conj Heat'(conj Res _))|exact IX'].
exists ix;auto.
Qed.
End Qz3589.

Module Qz358a.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qz1cd5 Qz84d Qz19c8 Qzc45 Qz3179 Qz2bae Qz317a Qz3169 Qzf Qza12 Qza0c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Import Qz317b Qz1839 Qz819 Qz166b Qza01.

Import Qz3570 Qz3569 Qz3547 Qzf20 Qzd81.

Lemma scan_word_target (sys:S) bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
forall p n a,P p n ->contained_word p n a ->
exists q c k,target_clear sys bs tx arr q /\instance_segments q c k /\contained_word c k a.
Proof.
intros Floor Key (Bounds & Buffer & (w & prev & Cache & Gap) & Rows) p n a Piece W.
destruct(scan_window_cover P tx (fun b len J=>proj2(Bounds b len J)) Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,instance_segments q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
exists q,c,k;refine(conj _ (conj Seg Cell)).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Limits d m Part);lia.
- split.
+ exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Gap b len e l B E);unfold segment_apart in *;lia.
+ intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_ & e & l & E & L & R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold segment_apart in *;lia.
Qed.

Theorem prior_runtime_avoids_scan (sys s:S) bs tx arr P msg fence first owns:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
runtime_tables_owning s bs tx msg fence first (prior_reservation sys bs tx arr owns) ->
runtime_tables_owning s bs tx msg fence first P.
Proof.
intros Low Key Clear (hp & old & fresh & warm & Ptr & A & Cap & Bl & Tx & Fm & After & Bound & B & T & O & F & W & Group & Nd & _).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Nd|intros p n Part;pose proof(proj1 Clear p n Part)as Span;lia]].
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Sep);split;[exact Ready|].
intros p n c k Part Seg.
pose proof(proj1 Clear p n Part)as Span.
assert(Positive:0<k).
{ destruct Ready as(_ & _ & Stride & _).
destruct Seg as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
apply covered_segment_clear;[lia|exact Positive|].
intros a Cell.
destruct(scan_word_target sys bs tx arr P Low Key Clear p n a Part Cell)as(q & d & m & Good & Piece & Inside).
specialize(Sep d m c k (or_intror(ex_intro _ q(conj Good Piece))) Seg).
unfold contained_word in Inside;unfold segment_apart in *;lia.
Qed.
End Qz358a.

Module Qz358b.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz358a Qzd81 Qz89e Qz1a70 Qz1569 Qz197e Qzf0f Qz145a Qzd78 Qz1a22 Qz1a19.

(* A runtime table segment is usable whenever it avoids the archived
   directory and vectors and the packet that is about to be written. *)
Definition available (P:word 64->N->Prop) (packet hp:word 64) (b:word 64) n:=
88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\segment_apart b n packet 96 /\avoids_scan P b n.

Theorem runtime_available (s:S) bs tx msg fence first owns P (packet hp:word 64) bytes:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first P ->
owns packet bytes ->96<=bytes ->heap_ptr_at s hp ->
(forall r,List.In r [bs;tx;msg] ->forall n,(r=bs /\n=80) \/ (r=tx /\n=72) \/ (r=msg /\n=176) ->
available P packet hp r n) ->
covers_runtime_lookup s bs tx msg owns (available P packet hp) /\
(forall top r,heap_ptr_at s top ->reusable_instance_ready s top r ->
gas_cell s tx 40=Word(table_address r) \/gas_cell s bs 72=Word(table_address r) ->
forall c k,instance_segments r c k ->available P packet hp c k).
Proof.
intros R Q Packet Size Ptr Cells.
destruct(join_reservations s bs tx msg fence first owns P R Q)
as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as ->.
assert(Cover:forall r,List.In r((os++fs)++ws) ->forall c k,instance_segments r c k ->available P packet hp c k).
{ intros r I c k Part;destruct(proj1 G r I)as(Live & Apart).
destruct(inner_segment_span s hp r c k Live Part)as(A & W & E).
pose proof(proj1 Live)as Lo;change(2701131776<=w2n(table_address r))in Lo.
unfold available;split;[lia|split;[exact W|split;[exact E|split]]].
- specialize(Apart packet bytes c k (or_introl Packet) Part);unfold segment_apart in *;lia.
- intros p n Z;destruct(Apart p n c k (or_intror Z) Part);[now right|now left]. }
split.
- intros top old fresh warm P0 L1 L2 L3 Gr a Cell.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s top hp bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s top hp tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s top hp msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm.
destruct Cell as[C|[C|[C|(r & c & k & J & Seg & C)]]].
+ exists bs,80;exact(conj(Cells bs ltac:(cbn;auto) 80 ltac:(auto)) C).
+ exists tx,72;exact(conj(Cells tx ltac:(cbn;auto) 72 ltac:(auto)) C).
+ exists msg,176;exact(conj(Cells msg ltac:(cbn;auto) 176 ltac:(auto)) C).
+ exists c,k;exact(conj(Cover r J c k Seg)C).
- intros top r Ht Ready [Tx|Block].
+ destruct(source_forall2_left _ _ _ Tr (Build_record_table 40 52 56 8) ltac:(cbn;auto 8))
as(q & I & (_ & Slot) & _).
change(gas_cell s tx 40=Word(table_address q))in Slot;rewrite Tx in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;exact I).
rewrite(reusable_address_unique s top hp r q Ready (proj1(proj1 G q J))Eq);exact(Cover q J).
+ destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Slot) & _).
change(gas_cell s bs 72=Word(table_address q))in Slot;rewrite Block in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact I).
rewrite(reusable_address_unique s top hp r q Ready (proj1(proj1 G q J))Eq);exact(Cover q J).
Qed.
End Qz358b.

Module Qz358c.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz358a Qzd81 Qz89e Qz1a70 Qz1569 Qz197e Qzf0f Qz145a Qzd78 Qz1a22 Qz1a19.


Import Qz358b.

Theorem scan_available (s:S) bs tx msg fence first owns P (packet hp buf arr old:word 64) bytes:
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first P ->
owns packet bytes ->96<=bytes ->heap_ptr_at s hp ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
88<=w2n buf ->w2n buf+64<=w2n tx ->avoids_scan P buf 64 ->
(forall c len,P c len ->w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) ->
(forall top r,heap_ptr_at s top ->instance_ready s top r ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
forall b len,instance_segments r b len ->available P packet hp b len) ->
account_scan_workspace s bs tx buf arr msg owns (available P packet hp) /\
forall top,heap_ptr_at s top ->registry_reservations (avoids_scan P) (available P packet hp) old top packet.
Proof.
intros R Q Own Size Ptr Lo BsKey Key Arr Room Buf End Keep Band Named.
pose proof R as(h & _ & _ & _ & H & _ & _ & Bt & Tf & Fm & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Cap:w2n packet+bytes<=w2n hp).
{ destruct R as(y & os & fs & ws & Y & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Y;rewrite Ptr in Y;injection Y as <-;exact(proj2(proj2(Bounds packet bytes Own))). }
assert(Prefix:forall (b:word 64) n,88<=w2n b ->24<=n ->w2n b+n<=w2n arr+128 ->
available P packet hp b n).
{ intros b n L W E;unfold available,segment_apart;repeat split;try lia;try (left;lia).
intros p k K;destruct(Band p k K)as(A & _);left;lia. }
assert(Suffix:forall (b:word 64) n,w2n tx<=w2n b ->24<=n ->w2n b+n<=w2n packet ->
available P packet hp b n).
{ intros b n L W E;unfold available,segment_apart;repeat split;try lia;try (left;lia).
intros p k K;destruct(Band p k K)as(_ & _ & A);right;lia. }
destruct(runtime_available s bs tx msg fence first owns P packet hp bytes R Q Own Size Ptr
ltac:(intros b _ n [(-> & ->)|[(-> & ->)|(-> & ->)]];[apply Prefix|apply Suffix|apply Suffix];lia))
as(Look & Tables).
split.
- unfold account_scan_workspace;split.
+ split;[apply Prefix;lia|intros top r Ht Ready Hit;exact(Tables top r Ht Ready (or_introl Hit))].
+ split;[unfold available,segment_apart;repeat split;try lia;try (left;lia);exact Keep|].
split;[apply Prefix;change (w2n(n2w 88:word 64)) with 88;lia|].
split;[|exact Look].
intros top r Ht Ready [Hit|Name].
* exact(Tables top r Ht (fresh_instance_is_reusable s top r Ready) (or_intror Hit)).
* exact(Named top r Ht Ready Name).
- intros top T;unfold heap_ptr_at in T;rewrite Ptr in T;injection T as <-.
intros b n (L & W & E & Sep & Safe);refine(conj L(conj W(conj E(conj Sep _)))).
right;exists b,n;repeat split;try lia;exact Safe.
Qed.
End Qz358c.

Module Qz358d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd80 Qzd77 Qzd7d Qz172a Qz176e Qz1210 Qz19b9 Qz26c5 Qz26c9 Qz1574 Qza0 Qz3307 Qz3352 Qzf20 Qza12 Qz2135 Qz17b6 Qz1a0 Qz2aaf Qz18ca.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz358a Qz3547 Qz3570 Qz3353 Qz1a70 Qz18bb Qza01.

Lemma publish_prior_runtime (sys x tailfin before b:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first
(prior_reservation sys bs tx arr owns) packet (w2n stop-w2n packet) ->
preserves_reservations x tailfin bs tx msg fence first ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
runtime_tables_owning b bs tx msg fence first owns /\
runtime_tables_owning b bs tx msg fence first P.
Proof.
intros owns (R & _) Pass (Tables & Db & Bb & Keep & Keys) Frame Msg Len Low Key Clear.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
set(ext:=prior_reservation sys bs tx arr owns).
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet (w2n stop-w2n packet)
(Pass ext R) (or_introl(or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) Msg Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Eb.
pose proof(runtime_tables_frame before b bs tx msg fence first ext Frame Eb)as Final.
split;[|exact(prior_runtime_avoids_scan sys b bs tx arr P msg fence first owns Low Key Clear Final)].
destruct Final as(h & old & fresh & warm & Ptr & A & Cap & B & T & F & M & End & Bs & Ts & Bl & Tr & W & (Group & Apart) & Nd & Bounds).
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Apart]|split;[exact Nd|intros c k J;exact(Bounds c k(or_introl J))]].
intros r I;destruct(Group r I)as(Live & Sep);split;[exact Live|].
intros c k p len J;exact(Sep c k p len(or_introl J)).
Qed.
End Qz358d.

Module Qz358e.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz2bac Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz316f Qz3353 Qz1445.

Import Qz357c Qz357f Qz3566.

Import Qz3580 Qz3581 Qz3582 Qz18bb Qzf0f Qz145a.

Import Qz3584 Qz3588 Qz3352 Qz3307 Qz2bb0 Qz32f8 Qz2b8d Qz176e Qz1a3a Qz1684.


Import Qz358b Qz358c Qz358a Qz3589 Qz358d Qz3493 Qz26c2 Qz357e Qz2b92 Qz317b Qz3570 Qz3350 Qz3583 Qza0c Qz1773 Qz1a70 Qz1a4a Qz3547 Qz1a37 Qz2b82.
End Qz358e.

Module Qz358f.
Import Qz2ba9 Qz2baa.
Import Qz3542.
Import Qz33c7.
Import Qz2b8d Qz26c5.
Import Qz33a4.
Import Qz2b98.
Import Qz317b Qza01.
Import Qzc42 Qz2ab8.
Import Qz317a Qz3169 Qz96.
Import Qz33a5.
Import Qz3161.
Import Qz315e.
Import Qz3160 Qz2a34.
Import Qz315f.
Import Qza0c.
Import Qz2bbe Qz1480.
Import Qz3306 Qz18ca Qzf20.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.

Import Qzd80 Qz1cd5 Qz26ad Qz2606 Qz2be Qz13fc Qz13fa Qzd77 Qz2689 Qz1480 Qzd Qzb Qz1665 Qzd7d Qz172a Qz45e Qz2a8f Qz116e Qz18cb Qz19d2 Qz1a4f Qz1a56 Qz1210 Qze13 Qz19b9 Qz9f8 Qz7ca Qz1661 Qz1d0 Qz130e Qza0 Qz2bb2 Qz2e75 Qz3173 Qz33bd Qz33c2 Qz3307 Qz3175 Qz33c3 Qz3357 Qz3393 Qz3353 Qz2bbe Qz3354 Qz3396 Qz30e3 Qz3167 Qz19cd Qzf Qz819 Qza12 Qz15 Qza01 Qz1a28 Qz19e8 Qz1a40 Qz1a57 Qz26d5 Qz2135 Qz26d2 Qz15af Qz19c5 Qz7b1 Qz7b0 Qz1a4a Qz1a0 Qz118b Qz1847 Qz1a3c.
Import Qz33c4 Qz33c5 Qz2ba8 Qz3177 Qz3179 Qz1cd1 Qz257 Qz1dd Qz1e3 Qz26 Qz1e Qzc45 Qz12c Qz19c8 Qz166b Qz848 Qz84d.
Import Qz33c6 Qz3174 Qz30f0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3543 Qz3567 Qz3568 Qz356b Qz356a Qz14d4 Qz14fc Qz19cd Qz19e8 Qz1a40 Qz1a28 Qz1505.

Import Qz3569 Qz356c.

Import Qz1583 Qz257 Qz13fa Qz143c Qz17e0 Qz209 Qza0.

Import Qz356d Qz3575 Qz2bac Qza01.

Import Qz3576 Qz357b Qz2b8e Qz2bc2 Qz3353 Qz1445.

Import Qz357c Qz357f Qz3566.

Import Qz3580 Qz3581 Qz3582 Qz18bb Qzf0f Qz145a.

Import Qz3584 Qz3588 Qz3352 Qz3307 Qz2bb0 Qz32f8 Qz2b8d Qz176e Qz1a3a Qz1684.


Import Qz358b Qz358c Qz358a Qz3589 Qz358d Qz3493 Qz26c2 Qz357e Qz2b92 Qz317b Qz3570 Qz3350 Qz3583 Qza0c Qz1773 Qz1a70 Qz3547 Qz1a37 Qz2b82.


Import Qz30e3 Qz1459 Qz150d Qz2bc3 Qz2bb2 Qz19c8 Qz1839 Qz1a4a Qz317a Qz33dd Qz33a5 Qz316f.

(* The account index itself is a permitted preservation target. Its
   header suffices to identify any ready instance at the next builder. *)
End Qz358f.

Module Qz3590.
Import Qz3541.
Import Qz353f.
Import Qz353c.
Import Qz353b.
Import Qz338d.
Import Qz2bac Qz2baa.
Import Qz3543.
Import Qz2b8d Qz1566.
Import Qz3544.
Import Qz33a4.
Import Qz3545 Qz3350 Qz3391 Qz2b8e Qz2bc2 Qz19cd Qz26c5.
Import Qz118b Qz1775 Qz848.
Import Qz3546.
Import Qz316f.
Import Qz70 Qz3547 Qzf20 Qz2ea5 Qz81c Qz3050 Qz2db5 Qzf58 Qz1a70.
Import Qz317b Qz166b Qza12.
Import Qz3309.
Import Qz3548.
Import Qz33d8.
Import Qz33d7.
Import Qz33c9 Qz33ca Qz2ef.
Import Qz316a Qz3169 Qz3353.
Import Qz12c Qz2bbe Qz1480.
Import Qz2bae.
Import Qz2bab Qz2ba7.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qz145a Qz1ef8 Qz3549 Qz354a Qz2706 Qzd80 Qz1cd5 Qz26ad Qzcf0 Qz13fc Qz13fa Qzd77 Qzf1f Qzd Qzb Qz190f Qz150d Qzcfb Qz45f Qzd7d Qz45e Qz96 Qz207 Qzd9f Qz26 Qz30c Qzcfa Qz19d2 Qz184e Qzd02 Qz1e Qz95b Qz2c4 Qze13 Qz9f8 Qz2df Qz18e9 Qz7ca Qz1928 Qzda3 Qz1dd Qz1d0 Qza0 Qz10f8 Qz30f0 Qz354b Qz354c Qz33dd Qz33c7 Qz354d Qz3175 Qz3566 Qz3302 Qz3174 Qz32e0 Qz3050 Qz3052 Qz2db5 Qz18bb Qzd8c Qz1e33 Qz312 Qz34c Qz782 Qz1e3 Qzf Qz819 Qza12 Qz15 Qz352 Qza01 Qz114b Qz1583 Qz1f70 Qz15af Qz7b1 Qz2ddd Qz7b0 Qz1a0 Qz114a Qz18b3 Qz1567.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The residual writer proofs receive the actual launch, driver and
   incorporation witnesses together, including the registered packet. *)
Import Qz3392.
Import Qz3576 Qz3569 Qz3570 Qz3575 Qz3357 Qz2bb2 Qz2e75 Qz3354 Qz1a70.

Import Qz357e Qz3584 Qz3585 Qz2bab Qz13d6.

Import Qz3589 Qz357f Qz3582 Qz357c Qz317b Qz1a40 Qz3566 Qz2b8e Qz2bc2 Qz3307 Qz1a0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem current_from_workspace (sys x tailfin before b:S) p site bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp0 oldX ext:
heap_ptr_at sys tx ->code sys=guest_table ->reached (function_body guestFn_process_unchecked_system_transaction) sys p before ->reached (function_body guestFn_process_unchecked_system_transaction) sys site x ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
registered_heap x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet (w2n stop-w2n packet) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
account_snapshot sys b bs tx ->transaction_fields_after_record b tx ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
(forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready sys tx ix ->apart_from(fun c len=>c=buf /\len=64)ix /\
history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx))) ->
history_scan_limits before dir tx ->w2n msg+176<=w2n packet ->
local_workspace b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index Limits Room Rest.
exact(current_from_saved_storage sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ext
HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index
(register_local_workspace sys x tailfin before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX
C At Frame Through Saved Room Fit Past Publish Limits Reads Index Rest)).
Qed.

Import Qz358e Qz358f Qz19b9 Qz176e Qz3569 Qz358d Qz18c0.
End Qz3590.

Module Qz3591.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

(* The witness cache can already have grown in an earlier transaction.
   Its arrays need only clear the original output allocations. *)
Definition cache_array_gap (bs arr:word 64) (item:table_instance) :=
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ w2n arr+128<=w2n b.

Lemma runtime_entry_cache (start s:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item owns:
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->owns b len) ->
entry_cache start s bs arr.
Proof.
intros Work Placed (h & Ptr & _ & _ & _ & Cache) Gap
(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Group & _) Own.
exists h,world,item;refine(conj Ptr(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Gap b len Seg)as[Low|Late];[now left|right;split;[exact Late|]].
intros top xs Bind Ready r I c k Sg.
assert(Old:forall q,List.In q old ->List.In q((old++fresh)++warm)).
{ intros q J;apply in_or_app;left;apply in_or_app;now left. }
assert(E:xs=old).
{ refine(reusable_bound_rows_agree s top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(fresh_instance_is_reusable s top q (Ready q Iq)).
- intros q Iq;exact(proj1(proj1 Group q(Old q Iq))). }
subst xs;exact(proj2(proj1 Group r(Old r I))b len c k(Own b len Seg Late)Sg).
Qed.


Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.

Lemma results_cache_keys key:
(key=strlit "ws" \/ key=strlit "heap_ptr") ->
call_global_check key (preserves_key key 5) frame_results=true.
Proof. intros [-> | ->];vm_compute;reflexivity. Qed.

(* Result stores touch the packet. A grown array may be above the
   packet, so protection of just the older words would be insufficient. *)
Theorem wrapper_results_cache (start s t:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item (owns:word 64->N->Prop) packet rv:
mapped s ->has_word s(strlit "out")packet ->
w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) ->
runtime_tables_owning t bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
entry_cache start t bs arr.
Proof.
intros M Out Before End Work Place (hp & Ptr & A & Cap & Low & Cache) Gap Apart Tables Run.
assert(Keys:forall k,k=strlit "ws" \/ k=strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (results_cache_keys k K) s t _ (proj1 M) Run). }
assert(Keep:forall a,w2n a+8<=w2n packet \/w2n packet+96<=w2n a ->memory t a=memory s a).
{ intros a Bound;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
refine(runtime_entry_cache start t bs arr tx msg fence first world item owns Work _ _ Gap Tables
(fun b len Seg Late=>proj2(Apart b len Seg Late))).
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Keep;left;lia.
- exists hp;split;[unfold heap_ptr_at;rewrite Keys by auto;exact Ptr|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t hp hp world item Cache (N.le_refl _) (Keys _ (or_introl eq_refl)) Domain Byte _)))).
intros b len a Reg Cell;apply Keep;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[left;lia|].
destruct(Gap b len Seg)as[Earlier|Late];[left;lia|].
pose proof(proj1(Apart b len Seg Late))as Sep;unfold segment_apart in Sep;lia.
Qed.
End Qz3591.

Module Qz3592.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.

Theorem process_results_cache (start s t:state 64 HostMemory.HostMemory) bs arr tx msg fence first world item (owns:word 64->N->Prop) packet bytes rv:
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->
witness_cache_after_workspaces start world ->cache_placed s world bs ->
live_cache s world item ->cache_array_gap bs arr item ->
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
entry_cache start t bs arr.
Proof.
intros M Out Room Owned End Work Place Live Gap Apart Tables Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
pose proof(w2n_lt hp)as Limit.
refine(wrapper_results_cache start s t bs arr tx msg fence first world item owns packet rv
M Out ltac:(lia) ltac:(lia) Work Place Live Gap Apart _ Run).
refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align
(conj(N.le_refl _)High) Room Owned _ _ Domain Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by lia;lia.
Qed.
End Qz3592.

Module Qz3593.
Import Qz248.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz1306 Qz1cd5 Qz20f7 Qz12c Qzd Qz257 Qzb Qz150d Qz45e Qz19be Qzd35 Qz150b Qz1e Qz7ca Qz1dd Qz9ab Qz1d0 Qz30ef Qz30f0 Qzf Qza12 Qz15 Qz9ca Qzd14 Qz1a0 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz30f1 Qz19c4 Qz3d5 Qz19ba.

Import Qz1865 Qzc45 Qz1bd Qza12 Qza0c Qz819 Qz12c Qz3c6 Qz1d1 Qz24e Qzdaa Qza14 Qz7b1 Qz1e3 Qz1d0 Qza0 Qz1db Qz7b0 Qzfff.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz2c1 Qz1757.

Import Qz185a Qz10c0.

Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz785.
Lemma entry_cache_same_data (start s t:state 64 HostMemory.HostMemory) bs arr:
(forall a,memory t a=memory s a) ->
(forall k,List.In k [strlit "heap_ptr";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Mem Keys Dom Byte (hp & world & item & H & Work & Cache & Place & Gap).
exists hp,world,item;refine(conj _(conj Work(conj _(conj _ _)))).
- unfold heap_ptr_at;rewrite Keys by(now left);exact H.
- eapply cache_regions_frame;[exact Cache|lia|apply Keys;now right;left|exact Dom|exact Byte|intros;apply Mem].
- destruct Place as(lo & hi & L & Forest).
pose proof Cache as(_ & (_ & Slot) & _ & Room & _).
exists lo,hi;split;[exact L|].
eapply cache_bounded_frame;[exact Forest|exact Slot|exact Room|intros;apply Mem].
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late R]];[now left|right].
split;[exact Late|];eapply same_memory_represented_rows;[exact Dom|exact Byte|exact Mem|exact R].
Qed.
End Qz3593.

Module Qz3594.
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
Import Qz2c1 Qzd Qzdf2 Qz10b7 Qz3c6 Qz1e Qz2ef Qz1dd Qz1d0 Qza0 Qzc41 Qz822 Qzf Qz1a0 Qz1e2 Qz9b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz10b8 Qz3593 Qz30f0 Qz30f1 Qz10b6 Qzd6a Qz9ca Qzd71 Qz150d Qzf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma entry_cache_frame (start x y:S) bs arr:
state_frame y=state_frame x ->entry_cache start x bs arr ->entry_cache start y bs arr.
Proof.
intros E;apply(entry_cache_same_data start x y bs arr).
- intros a;exact(f_equal (fun s=>memory s a) E).
- intros k _;exact(f_equal (fun s=>FLOOKUP(globals s)k) E).
- exact(f_equal (@memaddrs 64 _) E).
- exact(f_equal (@be 64 _) E).
Qed.

Section Update.
Context (root:prog 64)(initial start:S)(bs arr:word 64).
Local Abbreviation Live:=(fun x:S=>entry_cache start x bs arr).
(* A lookup can be followed by allocation of an empty account and a
   copy. Both operations preserve the previously allocated words. *)
Definition after_receipt_lookup (x:S):=
exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
forall y top,heap_ptr_at y top ->w2n hp<=w2n top ->
memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.















End Update.
End Qz3594.

Module Qz3595.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition process_cache_exit (start s:S) bs arr tx msg fence first packet :=
exists world item (owns:word 64->N->Prop) bytes,
owns fence (w2n first-w2n fence) /\
(forall b len,instance_segments item b len ->segment_apart msg 176 b len) /\
owns packet bytes /\96<=bytes /\
witness_cache_after_workspaces start world /\cache_placed s world bs /\
live_cache s world item /\cache_array_gap bs arr item /\
(forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
segment_apart b len packet 96 /\owns b len) /\
runtime_tables_owning s bs tx msg fence first owns.

Lemma process_exit_frame (start x y:S) bs arr tx msg fence first packet:
state_frame y=state_frame x ->
process_cache_exit start x bs arr tx msg fence first packet ->
process_cache_exit start y bs arr tx msg fence first packet.
Proof.
intros Frame (world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
refine(conj Own(conj End(conj Work(conj _(conj _(conj Gap(conj Apart _))))))).
- change(cache_placed(state_frame y)world bs);rewrite Frame;exact Place.
- exact(live_cache_same x y world item Live (f_equal (fun s=>(memory s,globals s)) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)).
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
assert(G:reusable_instance_group y h owns ((os++fs)++ws)).
{ refine(runtime_group_data_frame x y h h _ _ Group0 (N.le_refl _)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame) _).
intros;exact(f_equal(fun z=>memory z _) Frame). }
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(state_frame y));rewrite Frame;assumption end end.
Qed.

Theorem process_exit_to_wrapper (start mid post last ret:S) bs arr tx msg fence first packet:
mapped post ->state_frame post=state_frame mid ->has_word post(strlit "out")packet ->
evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) ->
state_frame ret=state_frame last ->w2n msg+176<=w2n packet ->
process_cache_exit start mid bs arr tx msg fence first packet ->
entry_cache start ret bs arr.
Proof.
intros M Frame Out Run Final Room Exit.
destruct(process_exit_frame start mid post bs arr tx msg fence first packet Frame Exit)
as(world & item & owns & bytes & Region & MsgGap & Own & End & Work & Place & Live & Gap & Apart & Tables).
apply(entry_cache_frame start last ret bs arr Final).
exact(process_results_cache start post last bs arr tx msg fence first world item owns packet bytes _
M Out Room Own End Work Place Live Gap Apart Tables Run).
Qed.
End Qz3595.

Module Qz3596.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3595 Qz30e8 Qz3126 Qz3124 Qzd80 Qzd77 Qzd8c Qzd7d Qzdfe Qz2e75 Qzd6c.

Lemma allocation_active (s:S) bs tx msg fence first (small owns:word 64->N->Prop):
message_tables_owning s bs tx msg fence first owns ->
(forall b len,small b len ->owns b len) ->
message_tables_owning s bs tx msg fence first small.
Proof.
intros (h & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds) Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.

(* Keep the original array gap when the cache was relocated in a
   previous transaction. The new output packet is allocated above it. *)
Theorem packet_cache_seed (start s en:S) bs pl rows n bo arr tx log buf msg fence first packet stop owns:
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start s bs arr ->
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start en bs arr tx msg fence first packet /\
creation_cache en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros (world & item & Gaps & Place & Live & Journal & Group)
(h & w & q & Hw & Work & W & _ & Gap) Tables Cover Heap Span Key.
destruct Live as(hp & H & A & Cap & Low & Ready).
pose proof Ready as(Name & (_ & Slot) & _ & _ & R).
destruct W as(Name0 & (_ & Slot0) & _ & _ & R0).
rewrite Name in Name0;injection Name0 as <-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(reusable_address_unique s hp h item q (fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ R0)Addr).
subst q.
pose proof(message_recover_ownership s bs pl rows n bo arr tx log _ msg fence first _
(allocation_active s bs tx msg fence first _ owns Tables Cover) Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold heap_ptr_at in Before,H;rewrite Before in H;injection H as <-.
pose proof Tables as(top & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr;rewrite Before in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap (N.le_refl _) Key Ready Place ltac:(lia))as(_ & NewPlace).
assert(NewLive:live_cache en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame s en packet stop world item Ready (proj1 Bounds) Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(cache_regions_fit s packet world item Low Ready b len Reg);unfold contained_word in Cell;lia. }
set(base:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop base Protected Before After Align
ltac:(lia) Bs Ts D B Keep)as More.
split.
- exists world,item,(add_interval base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj (or_intror(conj eq_refl eq_refl))(conj _ (conj Work(conj NewPlace(conj NewLive(conj _ (conj _
(seed_owned_runtime_tables en bs tx msg fence first _ More)))))))).
+ lia.
+ intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto.
+ intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(cache_regions_fit s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply seed_owned_runtime_tables.
exact(allocation_active en bs tx msg fence first base _ More
(fun b len Own=>or_introl Own)).
Qed.


Import Qz1abe.
Lemma creation_cache_frame (x y:S) bs pl rows n bo arr tx log buf msg fence first:
state_frame y=state_frame x ->
creation_cache x bs pl rows n bo arr tx log buf msg fence first ->
creation_cache y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame (world & item & Gaps & Place & Live & Journal & Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal
(owning_state_frame x y bs tx msg fence first _ Frame Group))))).
- change(cache_placed(state_frame y)world bs);rewrite Frame;exact Place.
- exact(live_cache_same x y world item Live (f_equal (fun s=>(memory s,globals s)) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)).
Qed.

Lemma allocation_heap_frame (s x y:S) packet stop:
table_heap_frame s x packet stop ->state_frame y=state_frame x ->
table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with |- ?Z => let app := eval pattern y in Z in lazymatch app with ?P _ => change(P(state_frame y));rewrite E;assumption end end.
Qed.
End Qz3596.

Module Qz3597.
Import Qzd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qzd80 Qzd77 Qz12c Qzb Qz190f Qzd7d Qz186a Qz2d81 Qz26 Qz1e Qz34b Qz2004 Qzdde Qz2d83 Qz348 Qz1757 Qz1e3a Qz2de5 Qz2de4 Qz2ef Qz7ca Qz1d0 Qz3487 Qz3489 Qz3499 Qz3488 Qz2ded Qz1839 Qz18d5 Qzd8c Qz1db Qzf Qz15 Qza01 Qz1a0 Qz1755 Qz1869 Qz18c4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz349a Qz18d2 Qz257 Qz9af Qzff3 Qzd6e Qz19c3 Qzf20.

Import alignment.

Import HostMemory.
Import Qz349d Qz30f0 Qz348a Qz3119 Qz30e8 Qz30ea Qz45e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz15 Qz1dd Qz1e3 Qza0 Qzb Qz348 Qz250 Qz1757 Qz18cf Qz18d2 Qz18d3 Qzd80 Qzf20 Qzd8c Qzd7d Qz34b Qz4b2 Qzd77 Qz1583 Qz1567 Qz176e Qz1568 Qz15af Qzd71 Qzd78 Qzd69 Qzd79 Qz3c6 Qzdfe Qz1a0 Qz1d0 Qza01 Qzd6c Qz12c Qz1865 Qz1755 Qzd04 Qz2c4 Qz150d.
Import Qz1839 Qz96 Qz84f Qza14 Qz26 Qz1db.
Import Qz1e Qz2ef Qz1e2 Qz9b Qz7ce.
Import Qz18d4 Qz18c0.
Import Qz819 Qz13fc.
Open Scope N_scope.


Import Qz349e Qz3595 Qz3594 Qz156f Qz313f Qzd9d Qz2629 Qz3596.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached process_body en p z ->creation_journal_names z log) ->
wrapper_packet_origin start lower process_body en msg packet ->reached Qz15.entry_call start process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->has_word en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
process_cache_exit start mid bs arr tx msg fence first packet.

Definition creation_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall route last packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz15.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached message_wrapper entry route_site route ->registered route ->
creation_cache route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
entry_cache start last bs arr.


Definition wrapper_cache_children site ls ret val:=
payment_children_for start lower bo arr pl rows n bs ws site ls ret val
(fun entry ptr msg tx log buf dir floor fence first owns watch=>
creation_cache site bs pl rows n bo arr tx log buf msg fence first ->
entry_cache start entry bs arr ->
(sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\
(ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).

Theorem wrapper_children_cache site ls ret val:
mapped start ->wrapper_cache_children site ls ret val ->
wrapper_cache_cases start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache)as(Process & Create).
destruct Layout as(Named & Region & Cell & Low & _ & _ & _ & _ & Cat).
assert(Visit:reached Qz15.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(message_buffer_allocated s ret val (proj1 Ms) Run)as(packet & -> & Hp & _).
assert(Origin:forall p en,reached message_wrapper s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(payment_registered_route s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Heap & Keys & Globals & Init).
pose proof(reached_return_time _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cache Tables (fun b len Own=>or_introl(or_introl Own)) Heap Span
(Globals (strlit "ws") ltac:(unfold storage_globals;cbn;tauto)))as(Placed & ColdCache).
destruct Low as[->|Low].
- apply(entry_cache_frame start last ret bs arr Frame).
exact(Create eq_refl route last packet stop (Origin _ _ To) AtRoute
End ltac:(lia) Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(ordinary_route_result_path route last packet msg (proj1 Mr) Out Msg
(system_guard_on_return route last msg ptr _ Msg Target Low End) End)
as(en & mid & frame & post & Inside & Body & EnFrame & Message & ResultAt & Post & Bind & Result).
pose proof(reached_return_time _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
refine(process_exit_to_wrapper start mid post last ret bs arr tx msg fence first packet
(path_mapped _ _ _ _ Mr ResultAt) Post Bind Result Frame Room _).
assert(Names:forall p z,reached process_body en p z ->creation_journal_names z log).
{ intros p z R.
exact(creation_journal_reached message_wrapper s _ z log (proj1 Ms)
ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ To (reached_trans _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(state_frame en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _ (or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names (Origin _ _ (reached_trans _ _ _ _ _ _ To Inside))
(reached_trans _ _ _ _ _ _ AtRoute Inside) Body ltac:(lia) Message Room Span
(allocation_heap_frame s route en packet stop Heap EnFrame) _
(registered_message_frame route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)
(creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)
(process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(state_frame en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End Qz3597.

Module Qz3598.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd80 Qz12c Qz190f Qzed2 Qz1626 Qz19f Qz1733 Qz1a9c Qzd6c Qz162b Qzdec Qz1639 Qz1bd Qzc45 Qz1934 Qzd81 Qz1659 Qza12 Qz848 Qzd7b Qz89e Qz18c4.
Open Scope N_scope.


Import Qz2e71 Qz15fd Qz834 Qze32 Qza0f Qz1c0 Qz1b6 Qz1650 Qz1935 Qzf20 Qz1a94.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzd80 Qz1cde Qz1f0b Qz1cd5 Qz1f5c Qz265b Qzd77 Qz12c Qz190f Qzd6c Qz2e75 Qz2e71 Qz30e7 Qzd8c Qzf20 Qz819 Qza12 Qza01 Qz18c4.
Open Scope N_scope.

Import Qz30e8.
Theorem fresh_storage_rows (s:S)bs pl rows count bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->(storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1)) ->owner_journal s tx log ->
exists address,floored_rows s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx) [].
Proof.
intros Active Base LogBound (Journal & Cap) ((address & _ & (_ & Addr) & EmptyRoot & Low & _) & Next)
(History & rn & Count & Limit & Targets).
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(leaf_table_slot s tx 32(table_address outer))in Slot.
assert(address=table_address outer)by(rewrite (proj2 Slot)in Addr;now injection Addr);subst address.

pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:truncate_row s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+journal_bytes<=w2n(table_address outer))by lia.
assert(Terminal:owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table [])).
{ pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
pose proof(Head 64 next (or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _ (proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
assert(Dir:transaction_storage_directory s tx hp log (n2w 0) outer []).
{ refine(conj Ts(conj Slot(conj _ (conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r []|intros r q []]. }

assert(NotOuter:forall i,w2n i<w2n rn ->gas_cell s(journal_slot log i)0=Word(table_address outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite EqI in Cell;injection Cell as <-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(owner_not_storage s tx fresh _ _ off Tr ND (proj2 Slot) Member At eq_refl). }
exists(table_address outer),[];split;[|apply pointer_floor_nil].
exists rn;refine(conj Count(conj Limit(conj _ (conj _ (conj _ (conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _ (conj eq_refl(conj Dir(conj _ (conj _ _))))));
[lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r []].
- intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & Key & Old & Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _);exact Gr.
- intros p(q & Bad & _);contradiction.
Qed.

(* A runtime table group is enough here. The untouched storage table
   has next = 1, which supplies the empty registry without ordered rows. *)
Lemma untouched_payment_bag (s:S)bs pl rows n bo arr tx log buf msg fence first:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->
(storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1)) ->
owner_journal s tx log ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Base Key Bound Names Cold Journal (ws & item & Loc & Placed & Cache & Gap & Group).
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(runtime_subset s bs tx msg fence first _ _ Group _).
intros b len R;left;exact R. }
destruct(fresh_storage_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Base Bound Names Cold Journal)
as(address & Rows).
pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Room & _).
assert(Apart:cache_key_apart ws item bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc b len Seg)as([Low|High] & _);lia. }
(* The key parameter reserves 32 bytes. The entire block key workspace
    is already separate, including after cache relocation. *)
exists ws,(block_key_address bs),(fun _ _=>False);split.
- exact(runtime_subset s bs tx msg fence first _ _ Group (fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _ (conj Rows _))))).
+ refine(cache_owned_return s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold segment_apart in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End Qz3598.

Module Qz3599.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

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


Import Qz3595 Qz15a1 Qz2dbf.
Import Qzd77 Qzd Qz190f Qz174c Qz17d2 Qz1935 Qz483 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz3318 Qz3315 Qz1a95 Qz18bb Qzf Qz819 Qz1a0 Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import Qz1a94 Qz193b Qz1a70 Qz1934 Qz432 Qz1a82 Qz1ef6 Qz3591.

Local Example restore_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

(* Only journal targets outside the fixed transaction rows need an
   additional separation proof, and only for arrays above the record. *)
Definition cache_journal_clear (s:S) (bs arr tx log:word 64) :=
forall world item,live_cache s world item ->cache_placed s world bs ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->
journal_separated s tx log b len.

Theorem restore_process_cache (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place & Cache & Gap & Apart & Tables).
pose proof(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 9) _ restore_ws s t _ (proj1 M) Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(restore_exit s t _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & (_ & _ & _ & Grow) & Reserve & Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top & _ & _ & _ & Ht & At & Ct & _).
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique s h hp H Ptr)as Eq;subst h.
destruct(Grow (w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1 & P1 & Le & _).
pose proof(warm_heap_unique last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
contained_word b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len (fun _=>False)L Size _
(Qz3315.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia. }
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last (empty_locals last) bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s last world bs lo hi (table_address item) Forest Eq Room).
intros a L U;apply(Below world (w2n bs-w2n world));unfold contained_word;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(cache_regions_frame s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(cache_regions_fit s hp world item Low Ready b len Reg)as(L & Size & Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+ exact(Below b len a L Size Early Cell).
+ destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(tracked_from_live s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(fun _=>False)Live Tables O (Clear world item Cache Place b len Seg Up Late)
ltac:(intros;contradiction) ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len (fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia.
Qed.
End Qz3599.

Module Qz359a.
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
Import Qz1cd5 Qz2118 Qz1a70 Qzd77 Qz12c Qz1935 Qz207 Qz36a Qzd6c Qzf58 Qz70 Qz1934 Qz1c4a Qza0 Qza1 Qz3060 Qz2e75 Qz2e9f Qz30e1 Qz3062 Qz1ba7 Qz1b21 Qzd8d Qzd81 Qz819 Qza12 Qz1a0.
Import Qz2ea5.
Import Qz1f6e.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Import Qz30e2 Qz3599 Qz18ca.

(* A restored row is either a fixed transaction slot or registered.
   Below the registry floor even the latter cannot reach the cache. *)
Lemma storage_replay_input (s:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first frames:
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
cache_journal_clear s bs arr tx log /\
exists address,floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Proof.
intros(_ & _ & _ & address & lo & prior & Le & Live & Floor & Gap).
split.
- intros world item Cache Place b len Seg Up Late cnt i hp r E Lt T H Ready No c k Part.
destruct Live as(count & inner & Name & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist & _).
rewrite Name in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
+ exfalso;apply No;exists 32;split;[cbn;auto|congruence].
+ destruct(N.le_gt_cases(w2n b+len)lo)as[Low|High].
* left;pose proof(Floor _ Reg);pose proof(reusable_table_start s hp r c k Ready Part);lia.
* apply(Gap hp r H Ready Reg b len c k);[|exact Part].
right;split;[lia|exists world,item;auto].
- exists address,prior;split;[exact Live|].
intros p R;exact(N.le_trans _ _ _ Le (Floor p R)).
Qed.
End Qz359a.

Module Qz359b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Import Parameters.
Import Qz15 Qz1d9 Qzf50 Qze16 Qz281 Qz8a Qz202 Qz348 Qz3bb Qze91 Qz340 Qzf51 Qzf52 Qz26 Qz7ca Qz7ad Qz2ef Qz9eb Qzaf Qz25e Qz1e.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf53 Qzf4f Qz47d Qzb0 Qz99 Qzc4.
Import Qz9c9 Qz30f Qz12dc.
Lemma epilogue_restore_at_entry {F}(s t:state 64 F)(P:state 64 F->Prop) lower:
code s=guest_table ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qz47d.epilogue_call s q x ->
calls_here q(strlit "state_restore")args ->Qz1d0.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame s ->P call ->P z) ->
evaluate(Qz47d.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached Qz47d.epilogue_call s(function_body guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with (rt:=rt)].
exists vs;exact(conj Args(conj L(returned_discard_has_clock _ _ _ _ Run))). }
cbv[function_body guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:state_frame(set_locals(locals s)z)=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _ (If ?g ?a ?b) _=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(ordinary_call_exit _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out (set_locals(locals en)out) eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site (conj eq_refl eq_refl) _ E _ eq_refl (Move en (set_locals locals2(dec_clock en)) eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(returned_discard_has_clock _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.

Import Qz30e2 Qz359a Qz3306 Qz2b8d Qz3599 Qz1935 Qz1a95 Qz18b3 Qz18b7 Qzd77.
Import HostMemory.

Lemma ordinary_replay_at_entry (s x:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf msg fence first frames dir:
state_frame x=state_frame s ->
caller_table_links s ->history_read_limit s dir (w2n tx) ->
storage_head bs pl rows n bo arr tx log buf msg fence first s frames ->
caller_table_links x /\history_read_limit x dir (w2n tx) /\cache_journal_clear x bs arr tx log /\
exists address,floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).
Proof.
intros Same Links Limit Head.
split;[exact(caller_table_links_frame s x Same Links)|].
split;[exact(history_limit_same s x dir (w2n tx) Same Limit)|].
apply(storage_replay_input x bs pl rows n bo arr tx log buf msg fence first frames).
exact(storage_head_eq bs pl rows n bo arr tx log buf msg fence first s x frames Same Head).
Qed.
End Qz359b.

Module Qz359c.
Import Qz13fc Qz14fd.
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
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.

Section Interval.
Variables (s t:S) (bs tx msg fence first hp top:word 64).
Hypotheses (H:heap_ptr_at s hp) (End:heap_ptr_at t top) (Al:aligned 3 top)
(Grow:w2n hp<=w2n top<=w2n heap_limit)
(Dom:memaddrs t=memaddrs s) (Byte:be t=be s).
Lemma cache_in_interval world item:
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
live_cache s world item ->cache_placed s world bs ->w2n bs<=w2n hp ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros W Keep (h & Ptr & A & Cap & Low & Ready) (lo & hi & Min & Forest) Bound.
pose proof(heap_fold s hp h H Ptr)as ->.
split.
- exists top;exact(conj End(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t hp top world item Ready (proj1 Grow) Dom Byte W Keep))))).
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Ready as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.

Variables (pl rows n bo arr log buf:word 64).
Hypotheses (BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
(Mem:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).

Lemma owning_interval (owns:word 64->N->Prop) world item:
runtime_tables_owning s bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & Layout)(q & os & fs & ws & Target).
pose proof(heap_fold s hp h H(proj1 Layout))as ->.
pose proof(heap_fold s hp q H(proj1 Target))as ->.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & W & G & _).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B' & T' & W' & G' & _).
assert(E:old=os /\fresh=fs /\warm=ws).
{ split;[|split].
- refine(bound_reusable_rows_unique s hp hp bs _ _ _ B B' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now left.
- refine(bound_reusable_rows_unique s hp hp tx _ _ _ T T' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;left;apply in_or_app;now right.
- refine(bound_reusable_rows_unique s hp hp msg _ _ _ W W' _ _);intros r I;
[refine(proj1(proj1 G r _))|refine(proj1(proj1 G' r _))];apply in_or_app;now right. }
destruct E as(<- & <- & <-).
assert(Lay:runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ destruct Layout as(P & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P0;exact(Ap b k c l(or_introl O)P0)]. }
assert(Keep:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;exact(Mem a (lookup_layout_above_block s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)
(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a C)). }
exact(keep_lookup_rows s bs tx msg fence first hp old fresh warm owns Target t top End Al Grow BG TG Dom Byte Keep).
Qed.
End Interval.

Import Qz21cc Qz130e.

Theorem packet_interval (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop) world:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
runtime_tables_owning t bs tx msg fence first other /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Name Mem More
(w & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s w item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & _ & Slot & (_ & Eq) & _ & Room & _).
rewrite Name in Slot;injection Slot as <-.
pose proof Group as(h0 & _ & _ & _ & Ptr0 & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(heap_fold s hp h0 H Ptr0)as ->.
assert(Low:w2n world<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
destruct(cache_in_interval s t bs hp top H Top Al Grow Dom Byte world item W Mem Live Place ltac:(lia))as(New & P).
pose proof(owning_interval s t bs tx msg fence first hp top H Top Al Grow Dom Byte pl rows n bo arr log buf BG TG
ltac:(intros;apply Mem;lia))as Frame.
split;[exact(Frame other world item Group More)|split].
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ world item Group Group))))).
- exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart
(Frame _ world item Group Tables)))))))).
Qed.
End Qz359c.

Module Qz359d.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz23ba Qz2200 Qz2202 Qz2629 Qz23fe Qz23fd Qz2400 Qzd77 Qze14 Qzd Qz257 Qz125c Qz12dc Qz13c3 Qz96 Qz136 Qz13c4 Qzd9f Qz26 Qzd6c Qz483 Qz1e Qz2ef Qz95a Qz1b4a Qz786 Qz375 Qz1ba5 Qz1dd Qz30f Qz1d0 Qz489 Qza1 Qz30e6 Qz31ca Qz31d6 Qz1c5e Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz1d8a Qz34dd Qza14 Qz12dc Qze14.
Section Effects.
Variable Reg:S->Prop.
Definition cache_prologue_writer (p:S) lower f:=
forall site x args b ls rt v y,
reached prologue p site x ->calls_here site f args ->
Qz1d0.entry_call x f args b ls rt ->
reached prologue p b (set_locals ls(dec_clock x)) ->
evaluate(b,set_locals ls(dec_clock x))=(v,y) ->finish_or_error v ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->Reg y.
Definition cache_prologue_sites (p:S) lower:=
cache_prologue_writer p lower (strlit "move_ether") /\
cache_prologue_writer p lower (strlit "run_precompile") /\
cache_prologue_writer p lower (strlit "emit_transfer_log").

Theorem cache_prologue_from_writers (p z:S) r lower:
(forall x y,mapped x ->operand_heap x y ->Reg x ->Reg y) ->
mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
cache_prologue_sites p lower ->Reg z.
Proof.
intros Frame Mp Init Run Flow Time (Move & Dispatch & Emit).
assert(Check:checked_effects prologue_mutates prologue=true)by(vm_compute;reflexivity).
set(Tracked:=delayed_registration Reg).
assert(Data:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte;apply(delay_move Reg x y);exact(conj(f_equal snd Eq)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq)))). }
pose proof(delay_force Reg Frame)as Force.
refine(Force z (checked_effects_sound prologue p Tracked Data prologue_mutates _ Mp _ Check p r z (reached_root _ _)(delay_here Reg p Mp Init) Run _)).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here x b ls rt v y At Prev Enter Body Good.
pose proof(path_mapped _ _ _ _ Mp At)as Mx.
refine(delay_here Reg y (mapped_preserved _ _ _ _ Body Mx) _).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Writer:cache_prologue_writer p lower f)by(destruct(mutates_names f Name)as[->|[->| ->]];assumption).
exact(Writer site x args b ls rt v y At Here Enter Visit Body Good ltac:(lia)
(Force _ (Data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev))).
Qed.
End Effects.
End Qz359d.

Module Qz359e.
Import Qz34db Qz34bf Qz1cd1 Qz13fa Qz13fc Qz18bb Qzd80.
Import Qz31d4 Qz3169.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz23ba Qz2403 Qz2629 Qz23fd Qz261a Qzd77 Qz309 Qz257 Qz125c Qz45f Qz12dc Qz45e Qz136 Qzd9f Qz26 Qz30a Qzd6c Qz465 Qz1e Qz78f Qz1b7c Qz375 Qz1dd Qz30f Qz1d0 Qz489 Qz30e6 Qz31d6 Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Import Qz31d4 Qz3169.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz23ba Qz2200 Qz2202 Qz2629 Qz23fe Qz23fd Qz2400 Qzd77 Qze14 Qzd Qz257 Qz125c Qz12dc Qz13c3 Qz96 Qz136 Qz13c4 Qzd9f Qz26 Qzd6c Qz483 Qz1e Qz2ef Qz95a Qz1b4a Qz786 Qz375 Qz1ba5 Qz1dd Qz30f Qz1d0 Qz489 Qza1 Qz30e6 Qz31ca Qz31d6 Qz1c5e Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz359c Qz1a0 Qz12c Qz9b Qz18e2 Qz192c Qz1f0b Qzd77 Qz13fc Qz359d Qz3595 Qz30e8 Qz130e Qz1cd5 Qz176e Qzf20 Qz18bb Qzd81.
Section Dispatch.
Variables (bo arr pl rows n bs cell msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Definition live_child_cache (start:S) (s:S):=
(runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)) /\
creation_cache s bs pl rows n bo arr tx log buf msg fence first /\process_cache_exit start s bs arr tx msg fence first packet.

Theorem dispatch_cache_writer input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=live_child_cache start in
reached Qz15.entry_call start prologue p ->active_child p child ->frame_record child ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
cache_prologue_writer Reg p lower (strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Init as((Tables & Registered) & Cold & Cache).
pose proof Cache as(ws & item & _ & _ & _ & _ & _ & _ & (Front & _) & _ & (_ & _ & _ & _ & _ & W & _) & _).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).
assert(Le:w2n ws<=w2n bs).
{ destruct Cache as(w & q & _ & _ & _ & _ & _ & _ & _ &
(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _) &
(_ & _ & _ & _ & _ & Name & (_ & Eq) & _ & Room & _) & _).
rewrite W in Name;injection Name as <-.
unfold gas_cell in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & End & Span).
assert(SB:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

assert(Mem:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Below;exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front W Ptr Lim Above Below Run Flow). }
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run). }
destruct(packet_interval start en y hp top bs pl rows n bo arr tx log buf msg fence first packet owns ws
Ptr End Align Span Dom Byte (All (strlit "bs") ltac:(cbn;tauto)) (All (strlit "ts") ltac:(cbn;tauto)) (All (strlit "ws") ltac:(cbn;tauto))
W Mem Tables Cold Cache)as(Group & New).
split;[split;[exact Group|]|exact New].
destruct Cold as(w0 & q0 & _ & _ & _ & _ & Own).
refine(proj2(registered_heap_owned_interval en y bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)
msg fence first hp top (w2n ws) (cache_ownership w0 q0 bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)
(or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first))
(path_mapped _ _ _ _ M Hit) (conj Own Registered) Ptr End Align Span Le ltac:(lia) ltac:(lia) _ Dom Byte Mem)).
intros name [<-|[<-|[<-|[<-|[]]]]].
1,2:apply All;cbn;tauto.
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (precompile_dispatch,en) C _ _ _ Run);vm_compute;reflexivity.
Qed.
End Dispatch.
End Qz359e.

Module Qz359f.
Import Qzf.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Import Qz1905 Qz190a Qz18c6 Qza12 Qza0c.
Local Opaque evaluate guest_table guestAst.

Import Qz2db8 Qz2d98 Qz190a Qz1e91 Qz2d99.
Local Abbreviation getter:=(function_body guestFn_get_account).

Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en key world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
w2n world<=w2n arr+128 ->w2n world<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz15.entry_call start getter en ->
(forall a,watch a ->w2n world<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch getter.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet sub x world D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(Range a W);destruct(Covered a W)as(b & len & O & [_ BoundA]);pose proof(Fits b len O).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem transfer_read_frame (body:prog 64) world input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz15.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Empty:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns (fun _=>False) body).
{ split.
- intros site f args x child ls rt r z Pick Visit Here Enter call Ev Flow Cut0 R.
exact(conj(proj1(proj1 Updates site f args x child ls rt r z Pick Visit Here Enter Ev Flow Cut0 R))(fun _ E=>False_rect _ E)).
- intros p x z v Kind To Ev End Reg.
exact(conj(proj1(proj2 Updates p x z v Kind To Ev End Reg))(fun _ E=>False_rect _ E)). }
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a ->memory u a=memory en a).
refine((fun out=>conj(proj1(proj1 out))(conj(proj1(proj2 out))(proj2(proj1 out))))(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)
body Checked (fun s=>commit_rows s tx fence /\W s) mid val _ _ _ Me Run Cut Empty Init (conj Storage(fun _ _=>eq_refl)))).
- intros s z h top Reg Frame (Q & Words).
split.
2:{ intros a Seen;rewrite <-(Words a Seen);apply(table_older_words _ _ _ _ Frame).
destruct (Before a Seen) as(b & len & O & [_ BoundA]).
destruct(proj1 Reg)as(h0 & os & fs & wm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
pose proof(Fit b len O);lia. }
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R ((S & h & Ptr & A) & Words).
split.
2:{ intros a Seen;exact(eq_trans(proj2(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R) a Seen)(Words a Seen)). }
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg (Q & Words).
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & Keep).
split;[|intros a Seen;exact(eq_trans(Keep a Seen)(Words a Seen))].
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x world D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz359f.

Module Qz35a0.
Import Qz9b Qz3c6 Qzf20.
Import alignment.
Import Qzc4 Qz2da Qza0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3595 Qz30e8 Qz3126 Qz3124 Qzd80 Qzd77 Qzd8c Qzd7d Qzdfe Qz2e75 Qzd6c.


Import Qz1ac2.
Import Qz2dbf Qz20f7 Qz1cd5 Qz1f0b Qz96 Qz12c.

Lemma live_placed_message_write (s t:S) bs hp top world item msg i:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->i<=168 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
(forall b len,instance_segments item b len ->segment_apart msg 176 b len) ->
live_cache s world item ->cache_placed s world bs ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros H Top Al Span Before Room Off W D B Keep Gap (h & Ptr & _ & _ & Low & Ready) (lo & hi & Min & Forest).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Ready as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
split.
- exists top;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(cache_regions_frame s t hp top world item Ready (proj1 Span) W D B _).
intros b len a Reg Cell;apply Keep.
+ pose proof(cache_regions_fit s hp world item Low Ready b len Reg);unfold contained_word in Cell;lia.
+ intros E;apply(f_equal w2n)in E;unfold contained_word in Cell.
destruct Reg as[(-> & ->)|Seg];[lia|destruct(Gap b len Seg);lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Earlier).
intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia].
Qed.

Theorem packet_cache_message_write (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet i:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
i<=168 ->i<>152 ->i<>160 ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Span Off AA AK W G D B Keep (world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr;auto);subst h.
destruct(live_placed_message_write s t bs hp top world item msg i H Top Al Span ltac:(lia) ltac:(lia) Off W D B Keep
(fun b len Seg=>proj2(proj2(Gaps b len Seg))) Live Place)as(New & P).
destruct(live_placed_message_write s t bs hp top w q msg i H Top Al Span ltac:(lia) ltac:(lia) Off W D B Keep MsgGap L Placed)as(NewQ & PQ).
split.
- exists world,item;refine(conj Gaps(conj P(conj New(conj Journal _)))).
exact(runtime_message_field_frame s t bs tx msg fence first _ hp top i Off AA AK Group
(or_introl(or_intror(conj eq_refl eq_refl))) H Top Al Span G D B Keep).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(runtime_message_field_frame s t bs tx msg fence first owns hp top i Off AA AK Tables Region H Top Al Span G D B Keep)))))))).
Qed.
End Qz35a0.

Module Qz35a1.
Import Qz3206.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qzd77 Qzd Qzb Qz190f Qz2d98 Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz81c Qzd78 Qz1d0 Qz3208 Qz3209 Qz1a8b Qz34ca Qz190a Qz2db6 Qz18bb Qz18d5 Qz2db8 Qz2d99 Qz1e3 Qzf Qz15 Qz190b Qz1ed3 Qz1ede Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Theorem payment_move_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz15.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine(proj2(proj1(proj2(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ (fun _=>False)
(fun s=>commit_rows s tx fence /\caller_table_links s) lower ret _ Me (conj InitialRows Links) Init
(Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun _ E=>False_rect _ E) _ Run Cut)))).
- intros x z h top _ R Frame Upper (C & W);split.
+ exact(commit_rows_heap_frame x z bs tx msg fence first owns h top (proj1 R) Protect Frame C).
+ exact(payment_runtime_frame x z bs tx msg fence first owns h top (proj1 R) Frame W).
- intros b u v value [->| ->] At Body Time Reg (Rows & Held).
+ assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value key D U P Nib Sponge Bl Arr Floor O To Body Time Room (fun _ E=>False_rect _ E) Sub (fun _ E=>False_rect _ E) Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (fun _=>False) u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O To Body Time Room
(fun _ E=>False_rect _ E) Sub (ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & End & W).
refine(conj End(conj(conj Next _)W)).
exact(proj1(payment_observed_links getter (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value (fun _=>False)
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D O) To Body Time Room Sub (fun _ E=>False_rect _ E) Updates
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) u lower bs tx msg fence first owns key (path_mapped _ _ _ _ M To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Addr Operand) Reg Held)).
+ assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
destruct(payment_nonce_commit u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
(path_mapped _ _ _ _ Me At) Addr Operand Sub Room BL ltac:(lia) ltac:(lia) ltac:(lia) Ju Cap Reg Rows Body Held)as(Next & End & L).
exact(conj End(conj(conj Next L)(fun _ E=>False_rect _ E))).
Qed.
End Qz35a1.

Module Qz35a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz12c Qzd Qz1cfd Qz12dc Qz2e8 Qz361 Qz96 Qz2d0 Qz136 Qzc4 Qzd9f Qz377 Qz483 Qz1e Qz2ef Qz36b Qz375 Qz30f Qz1d0 Qza14 Qza0 Qza1 Qz1a8b Qz1d00 Qz18bb Qz18c0 Qz1971 Qz1e3 Qzf Qz196f Qzda0 Qz1b32 Qz374 Qz1a0 Qzdfe Qz18b3.
Import Qzee5 Qz1574 Qz362.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
(* The same traversal can carry a storage invariant alongside the caller's
   table links. Local changes, exception handling and the tail stores all
   supply older-word frames. *)
Definition startup_frames (Inv:state 64 F->Prop):=
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\
(forall x y hp q r,mapped x ->table_heap_frame x y hp hp ->
(q=function_body guestFn_frame_exception \/globals y=globals x) ->
evaluate(q,x)=(r,y) ->Inv x ->Inv y).

Definition payment_transfer_sites (Inv:state 64 F->Prop) (s:state 64 F) lower:=forall en,
reached (function_body guestFn_frame_start) s prologue en ->state_frame en=state_frame s ->
lower<=clock(snd(evaluate(prologue,en))) ->reg en ->
forall site f args x body ls rt r z,creation_transfer_call f=true ->calls_here site f args ->
reached prologue_prefix (prologue_entry en msg) site x ->Qz1d0.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->reg x ->
caller_table_links x ->reg z ->Inv x ->caller_table_links z /\Inv z.

Theorem payment_start_observed(Inv:state 64 F->Prop)(s t:state 64 F) child rec ret lower (watch:word 64->Prop):
watch(msg+n2w 104)%w ->
(forall a,watch a ->w2n a+8<=w2n packet \/handler_outside child rec a) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
active_child s child ->frame_record child ->empty_word s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
gas_cell s msg 104=Word(n2w 0) ->gas_cell s child 112=Word msg ->
creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s lower ->
startup_frames Inv ->Inv s ->payment_transfer_sites Inv s lower ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->
caller_table_links s ->reg t /\caller_table_links t /\Inv t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros CodeCell Safe M Owned Room Active Fr Empty Cur Low Gap Zero Link Sites (Data & Heap) Seed Actions Run Time Init Links.
set(G:=fun x:state 64 F=>reg x /\(forall a,watch a ->memory x a=memory s a) /\caller_table_links x /\Inv x).
assert(Initial:G s)by exact(conj Init(conj (fun _ _=>eq_refl) (conj Links Seed))).
assert(Same:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W & V & IX);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a K))|split;[exact(caller_table_links_frame x y E V)|]].
exact(Data x y (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)IX). }
assert(Scratch:forall q (x y:state 64 F) r,mapped x ->scratch_frame x y ->(q=function_body guestFn_frame_exception \/globals y=globals x) ->evaluate(q,x)=(r,y) ->(forall a,handler_outside child rec a ->memory y a=memory x a) ->G x ->G y).
{ intros q x y r Mx (Keys & Words) Kind Ex High (R & W & V & IX).
destruct(evaluate_invariants _ _ _ _ Ex)as(Dom & _ & Byte & _).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Mx R Owned Room Frame _ _);apply Keys;cbn;tauto|].
split;[|exact(conj(payment_runtime_frame x y bs tx msg fence first owns hp hp (proj1 R) Frame V)(Heap x y hp q r Mx Frame Kind Ex IX))].
intros a K;refine(eq_trans _ (W a K));destruct(Safe a K)as[B|A];[apply Words;destruct(Fits _ _ Owned)as(_ & _ & Hi);lia|exact(High a A)]. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->G x ->G y).
{ intros x y Mx Eq Dom Byte (R & W & V & IX);pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(Data x y Eq Dom Byte IX)as IY;injection Eq as Mem Gl.
assert(H:table_heap_frame x y h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mx R Owned Room H _ _);now rewrite Gl|split;[intros a K;rewrite Mem;exact(W a K)|exact(conj(payment_runtime_frame x y bs tx msg fence first owns h h (proj1 R) H V)IY)]]. }
destruct(frame_start_bound_result s t ret (proj1 M) Run)as(en & z & before & last & Entry & C & At & Path & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Men.
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->finish_or_error r ->G z).
{ intros r Ev Good; assert(LinkEn:gas_cell en child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Entry)Link)).
assert(Aen:active_child en child)by(change(active_child(state_frame en)child);now rewrite Entry).
assert(Den:memaddrs en(child+n2w 112)%w)by(exact(scalar_frame_access en child 112 Men Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message en child msg Aen Den LinkEn)|reflexivity]]. }
assert(Pre:reached prologue en prologue_prefix(prologue_entry en msg))by(eapply reached_child;[exact Both|constructor]).
refine(creation_prologue_result en z child msg r G Men Aen Den LinkEn Move _ _ (Same s en Entry Initial) Ev Good).
- intros x (_ & W & _);unfold gas_cell;rewrite(W _ CodeCell);exact Zero.
- intros site f args Q Here x b ls rt o y Visit Px Enter Ex Flow.
pose proof(reached_return_time _ _ _ _ At)as PrologueTime;rewrite Run in PrologueTime;cbn[snd]in PrologueTime.
pose proof(proj1 Px:reg x)as Rx.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Pre(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)))as Nested.
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites en At Entry ltac:(lia) (proj1(Same s en Entry Initial)) site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia) Rx)as((Ry & Keep) & Logs).
split;[exact Ry|split;[intros a K;exact(eq_trans(Keep a K)(proj1(proj2 Px)a K))|]].
exact(Actions en At Entry ltac:(lia) (proj1(Same s en Entry Initial)) site f args x b ls rt o y Q Here Visit Enter Ex Flow ltac:(lia) Rx (proj1(proj2(proj2 Px))) Ry (proj2(proj2(proj2 Px)))). }
assert(Work:G before /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\mapped before).
{ destruct Path as[(v & Ev & Done & E)|(err & handler & Ev & Err & E & Hcode & Catch)].
- split;[exact(Same z before E (Body _ Ev Logic.I))|].
split;[rewrite(f_equal (@globals _ _) E:globals before=globals z),(proj2(prologue_active_globals en z _ C Ev)),(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur|].
change(mapped(state_frame before));rewrite E;exact(mapped_preserved _ _ _ _ Ev Men).
- destruct(caught_handler_body handler before err Hcode Err Catch)as(v & ls & u & rv & _ & Arg & Hand & Res).
set(h:=set_locals ls(dec_clock handler))in *.
assert(Eh:state_frame h=state_frame z)by exact E.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite Eh;exact(mapped_preserved _ _ _ _ Ev Men)).
pose proof(prologue_active_globals en z _ C Ev)as(A & K).
assert(Ah:active_child h child)by(unfold active_child;rewrite(f_equal (@globals _ _) Eh:globals h=globals z),A,(f_equal (@globals _ _) Entry:globals en=globals s);exact Active).
assert(Kh:FLOOKUP(globals h)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eh:globals h=globals z),K,(f_equal (@globals _ _) Entry:globals en=globals s);exact Cur).
assert(Em:empty_word h)by(change(empty_word(state_frame h));rewrite Eh;refine(global_word_after _ en z _ _ _ Ev);change(empty_word(state_frame en));now rewrite Entry).
pose proof(exception_scratch_frame h u child rec v rv Mh Em Ah Kh Fr Low Gap Arg Hand)as Foot.
split;[apply(Same u before Res);exact(Scratch _ h u _ Mh Foot (or_introl eq_refl) Hand (proj2(exception_frame_keys h u child rec v rv startup_catalog_keys handler_catalog_keys Mh Em Ah Kh Fr Gap Arg Hand)) (Same z h Eh(Body _ Ev eq_refl)))|].
split;[rewrite(f_equal (@globals _ _) Res:globals before=globals u);exact(proj1(proj2(handler_stops_pc h u child rec rv (proj1 Mh) Ah Kh Hand)))|].
change(mapped(state_frame before));rewrite Res;exact(mapped_preserved _ _ _ _ Hand Mh). }
destruct Work as(Gb & Kb & Mb);enough(G t)by exact(conj(proj1 H)(conj(proj1(proj2(proj2 H)))(conj(proj2(proj2(proj2 H)))(proj1(proj2 H))))).
apply(Same last t End).
destruct(startup_tail_writes before last rec ret Kb Tail)as(Gl & Stores).
apply(Scratch startup_tail before last (Some(panSem.Return ret)) Mb);[|exact(or_intror Gl)|exact Tail| |exact Gb].
2:{ intros a A;destruct Stores as[E|(_ & Keep)];[now rewrite E|exact(Keep a(proj2 A))]. }
split;[intros;now rewrite Gl|].
intros a LowA;destruct Stores as[E|(_ & Writes)];[now rewrite E|apply Writes;intro Eq;subst a].
destruct Fr as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
rewrite frame_slot_offset in LowA by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Transfers.
End Qz35a2.

Module Qz35a3.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1193 Qz163 Qz505 Qz2c1 Qz12c Qzd Qzb Qz118c Qz1e Qzc58 Qz2ef Qza0 Qza1 Qz1dd Qz1d0 Qz822 Qzf Qz1197 Qz170 Qz1a0 Qzdfe Qz1e2 Qz1194 Qzc7 Qz9b.

Module Receiver.
Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem receiver_balance_workspace {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.


End Receiver.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz10b5.
Import Qzd Qz1ed1 Qzb Qz1ed5 Qz1ed4 Qzd6c Qz63c Qz1d1 Qz1e Qze13 Qz2ef Qz311 Qz95a Qza1 Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qza01 Qz84f Qz1e2.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz10b6 Qz1ed2 Qz1196 Qz1195 Qzdfe Qz1a0 Qz9b Qz12dc Qz959 Qz483.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzdaa Qza0.
Local Opaque guest_table.
Theorem transfer_workspace {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(Receiver.receiver_balance_workspace s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz35a3.

Module Qz35a4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3595 Qz30e8 Qz3126 Qz3124 Qzd80 Qzd77 Qzd8c Qzd7d Qzdfe Qz2e75 Qzd6c.


Import Qz1ac2.
Lemma live_placed_at_open (s t:S) bs hp top world item:
table_heap_frame s t hp top ->w2n bs<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
live_cache s world item ->cache_placed s world bs ->
live_cache t world item /\cache_placed t world bs.
Proof.
intros Frame Bound W (h & Ptr & A & Cap & Low & Ready) Place.
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(placed_cache_frame s t hp top hp bs world item Frame (N.le_refl _) W Ready Place Bound)as(New & Placed).
split;[|exact Placed].
destruct Frame as[Before After Align Bounds Bs Ts D B Keep].
exists top;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame s t hp top world item Ready (proj1 Bounds) W D B _).
intros b len a Reg Cell;apply Keep.
pose proof(cache_regions_fit s hp world item Low Ready b len Reg);unfold contained_word in Cell;lia.
Qed.

Theorem packet_cache_open (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet:
table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Frame W (world & item & Gaps & Place & Live & Journal & Group)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp top world item Frame ltac:(lia) W Live Place)as(New & P).
destruct(live_placed_at_open s t bs hp top w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
split.
- exists world,item;exact(conj Gaps(conj P(conj New(conj Journal
(owning_heap_frame s t bs tx msg fence first _ hp top Group Frame))))).
- exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp top Tables Frame)))))))).
Qed.
End Qz35a4.

Module Qz35a5.
Import Qz30f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start p s ->lower<=clock t ->
((p=commit /\creation_journal_names s log) \/ (p=getter /\wrapper_packet_origin start lower getter s msg packet)) ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
creation_journal_bounds bs tx log bo arr floor ->
commit_rows s tx fence ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
Live s ->commit_rows t tx fence /\Live t.
Proof.
intros D Start U P Root Time Kind M Addr (KeyFit & Query) Owned Room (BL & LB & BA & AT & AF) Rows Run
((Tables & Catalog) & (w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
assert(Q:owned_query 20 R key).
{ split;[exact KeyFit|intros a A;destruct(Query a A)as(b & len & O & C);exists b,len;split;[now left|exact C]]. }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).
assert(Sub:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len).
{ intros b len [B|(-> & ->)];[right;left;now left|now left]. }
assert(Cover:forall a,watch a ->exists b len,R b len /\contained_word b len a).
{ intros a (_ & b & len & O & C & _);exists b,len;auto. }
assert(Post:commit_rows t tx fence /\
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first R packet(w2n stop-w2n packet) /\
forall a,watch a ->memory t a=memory s a).
{ destruct Kind as[(-> & J & Cap)|(-> & Origin)].
- exact(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch key ret
M Addr Q Sub Room (fun a Seen=>or_intror(Cover a Seen))
ltac:(intros a (_ & _ & _ & _ & _ & Outside);exact Outside) BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap (conj Full Catalog) Rows Run).
- destruct Work as(Front & _ & _ & nib & Nib & Early).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
subst start.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s key w
D U P Order Front ltac:(lia) ltac:(lia) ltac:(lia) Origin Root (fun a Watch=>proj1 Watch) Sub Cover Addr Q)as Updates.
exact(transfer_read_frame getter w input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop R watch s t ret
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Order Front ltac:(lia) Origin Root Run Time Room Cover Sub
(ex_intro _ key(conj Addr Q)) Updates (conj Full Catalog) Rows). }
destruct Post as(Next & (New & Cat) & Keep).
split;[exact Next|].
pose proof New as(top & _ & _ & _ & After & Al & Limit & _).
destruct(returning_marked_heap_floor p s t (w2n h) ret (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity)
(ex_intro _ h(conj H(conj(N.le_refl _)Max))) Run)as(top' & Ptr & Grow & _).
unfold heap_ptr_at in After;rewrite After in Ptr;injection Ptr as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,s) (proj1 M) ltac:(destruct Kind as[(-> & _)|(-> & _)];reflexivity) _ _ Run) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s h item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split;[split;[exact(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New)|exact Cat]|split].
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End Qz35a5.

Module Qz35a6.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzdfe Qz17aa Qz18ba Qzf20 Qz176e Qz1568 Qz13fc Qz1e Qzf Qzd Qzee5 Qz1574 Qz1572 Qzda3 Qz136 Qz96 Qz2d0 Qz819.
Open Scope N_scope.

Import Qz18bb Qza1.
Import Qz1ee1 Qza0 Qza14 Qz489 Qz30f Qz12dc Qz1d0 Qz1dd Qz1e3 Qz959 Qz95a Qz1e2 Qz2ef Qz1a0 Qz9b Qzb.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.

Import Qz35a3 Qz35a4 Qz359e Qz359d Qz30e8 Qz3595 Qz125c Qz375.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35a5 Qz1ed3 Qz1ede Qz2db8 Qz190f Qz1e91 Qz18d5 Qz7ca Qz81c Qz1f0b Qz192c Qzd77 Qz15.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Strong s:=(commit_rows s tx fence /\Live s).
Definition move_seed (s:S):=
commit_rows s tx fence /\
exists sender recipient,has_word s(strlit "sender")sender /\has_word s(strlit "recipient")recipient /\
owned_query 20 owns sender /\owned_query 20 owns recipient.

Theorem transfer_seed_return input ctxt s0 k (en t:S) lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
(forall s,reached move en commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Live en ->move_seed en ->Live t.
Proof.
intros D Start U P Root Origin Journal Geo M Owned Room Run Cut Init (Rows & sender & recipient & Sender & Recipient & QS & QR).
set(R:=fun x:S=>exists y,mapped y /\Strong y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & (_ & (Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->
FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->Strong v).
{ intros u v h top Mu (Initial & Ru & Cold & Cache) Frame W Names Ix.
split.
{ destruct Cold as(world & item & _ & _ & _ & _ & Tables).
exact(commit_rows_heap_frame u v bs tx msg fence first _ h top Tables (or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) Frame Initial). }
split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
exact(packet_cache_open start u v h top bs pl rows n bo arr tx log buf msg fence first packet Frame W Cold Cache). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D0 & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;pose proof(Extract u Ru)as State.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct Kind as[->| ->].
- destruct(transfer_getter_address en u sender recipient (proj1 M) At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
assert(Route:(b=commit /\creation_journal_names u log) \/ (b=getter /\wrapper_packet_origin start lower getter u msg packet)).
{ destruct Kind as[->| ->];[right|left;exact(conj eq_refl (Journal _ At))].
destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
split;[reflexivity|exists o,ls,ret0].
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
pose proof(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower b u v key value D Start U P (reached_trans _ _ _ _ _ _ Root At) ltac:(lia)
Route (path_mapped _ _ _ _ M At) Addr Operand Owned Room Geo (proj1 State) Ex (proj2 State))as End.
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact End. }
apply(fun Rt=>proj2(Extract t Rt));refine(transfer_workspace en t R ret M (Intro en M (conj Rows Init)) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame W A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.


Definition move_seeds (p:S) lower:=
forall site x args ls rt v y,
reached prologue p site x ->calls_here site(strlit "move_ether")args ->
Qz1d0.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move (set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed (set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k (p:S) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->cache_prologue_writer Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(B:b=move)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args move ls rt r C ltac:(vm_compute;reflexivity) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move (set_locals ls(dec_clock x)) msg packet).
{ destruct Origin as(o & ls0 & ret0 & V & E & Ex0 & C0 & N & Hp & Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(transfer_seed_return input ctxt s0 k _ _ lower value D Start U P (reached_trans _ _ _ _ _ _ Root Visit) O
(fun s Path=>Journal s (reached_trans _ _ _ _ _ _ Visit Path)) Geo (path_mapped _ _ _ _ Mp Visit) Owned Room Run Time Init
(Sites site x args ls rt value y At Here Enter Visit Run Time Init)).
Qed.
End Transfer.
End Qz35a6.

Module Qz35a7.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz788 Qz190f Qz1cfd Qz1b78 Qz2daa Qz12dc Qzd7d Qz13c3 Qz45e Qz96 Qz136 Qz2dba Qz2dbc Qz13c4 Qzc4 Qze0d Qzd9f Qz26 Qzd6c Qz377 Qz483 Qz1e Qz959 Qz869 Qz2ef Qz7ca Qz36b Qz81c Qzd78 Qz95a Qz375 Qz118d Qz1dd Qz30f Qz1d0 Qz2db7 Qza0 Qz1a8b Qz35a1 Qz35a2 Qz190a Qz18bb Qz18c0 Qz1b47 Qz18d5 Qz2db8 Qz2db9 Qz1c5e Qz1e3 Qzf Qz819 Qz15 Qz1a0 Qzdfe Qz13c7 Qz1e2 Qz1b46 Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz359e Qz35a6 Qz30e8 Qz192c Qz1e91 Qz1f0b Qzd80 Qzf20 Qza0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Definition transfer_fields (s:S) msg tx fence frame owns:=
commit_rows s tx fence /\gas_cell s frame 112=Word msg /\
(exists src,gas_cell s msg 16=Word src /\owned_query 20 owns src) /\
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst).

Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma transfer_fields_move (p:S) child lower:
mapped p ->active_child p child ->frame_record child ->Live p ->
transfer_fields p msg tx fence child owns ->
move_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p lower.
Proof.
intros Mp Ap Fr (RegP & (world & item & _ & _ & _ & _ & Tables) & _) (Rows & LinkP & (src & From & QS) & dst & Dst & QD)
site x args ls rt v y Caller Here Enter At Run Time Init.
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
destruct(returning_transfer_fields p x site args move ls rt child msg src dst Mp Caller Here Ap Dp LinkP From Dst Enter)
as(_ & Sender & Recipient).
set(en:=set_locals ls(dec_clock x)).
split;[|exists src,dst;auto].
pose proof(proj1 RegP)as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
exact(commit_rows_heap_frame p en bs tx msg fence first _ h h Tables
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) F Rows).
Qed.

Lemma transfer_fields_launch (post launch p:S) hp child:
Live post ->table_heap_frame post launch hp hp ->state_frame p=state_frame launch ->
gas_cell p child 112=gas_cell post child 112 ->
transfer_fields post msg tx fence child owns ->transfer_fields p msg tx fence child owns.
Proof.
intros (_ & (world & item & _ & _ & _ & _ & Tables) & _) HF Eq Link
(Rows & Msg & (src & From & QS) & dst & Dst & QD).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & MF & FH & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ HF))as E;injection E as ->.
split.
- change(commit_rows(state_frame p)tx fence);rewrite Eq.
exact(commit_rows_heap_frame post launch bs tx msg fence first _ hp hp Tables
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _)) HF Rows).
- split;[exact(eq_trans Link Msg)|].
assert(Keep:forall off,off<=32 ->gas_cell p msg off=gas_cell post msg off).
{ intros off Bound;rewrite(f_equal(fun z=>gas_cell z msg off)Eq:gas_cell p msg off=gas_cell launch msg off).
unfold gas_cell;apply(table_older_words _ _ _ _ HF);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exists src;rewrite Keep by lia|exists dst;rewrite Keep by lia];auto.
Qed.
End Transfer.
End Qz35a7.

Module Qz35a8.
Import Qz89e Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qz18c6 Qzf0f Qzd7b Qz145a Qzc42 Qza0c Qz2db8.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz788 Qz190f Qz1cfd Qz1b78 Qz2daa Qz12dc Qzd7d Qz13c3 Qz45e Qz96 Qz136 Qz2dba Qz2dbc Qz13c4 Qzc4 Qze0d Qzd9f Qz26 Qzd6c Qz377 Qz483 Qz1e Qz959 Qz869 Qz2ef Qz7ca Qz36b Qz81c Qzd78 Qz95a Qz375 Qz118d Qz1dd Qz30f Qz1d0 Qz2db7 Qza0 Qz1a8b Qz35a1 Qz35a2 Qz190a Qz18bb Qz18c0 Qz1b47 Qz18d5 Qz2db8 Qz2db9 Qz1c5e Qz1e3 Qzf Qz819 Qz15 Qz1a0 Qzdfe Qz13c7 Qz1e2 Qz1b46 Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz359e Qz35a6 Qz30e8 Qz192c Qz1e91 Qz1f0b Qzd80 Qzf20 Qza0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz2db8 Qz1905 Qz35a7 Qz2dbf.

Lemma commit_rows_message_write (s t:S) bs tx msg fence first owns h top i:
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->i<=168 ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Own Ptr Top Span Off D B Ts Keep (Storage & bound & Hb & Seed).
destruct R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _ & _ & _ & Tx & _ & Gr & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
assert(Address:w2n(msg+n2w i)%w=w2n msg+i)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
split.
{ refine(carried_storage_before s t tx fence Storage D Ts _);intros;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
exists top;split;[exact Top|refine(raise_account_row t tx h top _ Span)].
apply(creation_account_row_frame s t tx h Seed D B).
- unfold gas_cell;apply Keep;[|intros E;apply(f_equal w2n)in E];repeat rewrite frame_slot_offset in * by(pose proof(w2n_lt h);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h h q r Rq (fresh_instance_is_reusable s h r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s h r b len Ready Seg)as(L & H).
apply Keep;[lia|intros E;apply(f_equal w2n)in E;destruct Separation;lia].
Qed.

Theorem transfer_fields_message_write (s t:S) bs tx msg fence first owns h top i frame (reg:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first reg ->reg fence (w2n first-w2n fence) ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->i<=168 ->i<>16 ->i<>32 ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n h ->a<>(msg+n2w i)%w ->memory t a=memory s a) ->
gas_cell t frame 112=gas_cell s frame 112 ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros R Own Ptr Top Span Off S16 S32 D B Ts Keep Link (Q & L & Src & Dst).
split;[exact(commit_rows_message_write s t bs tx msg fence first reg h top i R Own Ptr Top Span Off D B Ts Keep Q)|].
destruct R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Eq:forall j,j<=168 ->j<>i ->gas_cell t msg j=gas_cell s msg j).
{ intros j Range Diff;unfold gas_cell;apply Keep;[|intros E;apply(f_equal w2n)in E];
repeat rewrite frame_slot_offset in * by(pose proof(w2n_lt h);lia);lia. }
rewrite Link,(Eq 16 ltac:(lia) ltac:(lia)),(Eq 32 ltac:(lia) ltac:(lia));auto.
Qed.
End Qz35a8.

Module Qz35a9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz85b Qz12c Qzd Qz257 Qz4f8 Qze9e Qzb Qz791 Qzde1 Qz12dc Qzd7d Qz37d Qz96 Qz136 Qze0d Qz176e Qzd9f Qz18cb Qz483 Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz18d6 Qz18dd Qz2ef Qz36b Qze8f Qze16 Qzda3 Qz30f Qz1d0 Qza14 Qz489 Qza1 Qz18ce Qz1773 Qz18d5 Qz34c Qz1e3 Qzf20 Qzf Qz15 Qz9f4 Qz1a0 Qz209 Qz1e3b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c90 Qz35a0 Qz35a8 Qz35a7 Qz30e8 Qz3595 Qz359e Qz9b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).

Definition depth_data (s:S):=
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation s msg) /\
(creation_cache s bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start s bs arr tx msg fence first packet) /\
transfer_fields s msg tx fence ev addresses.

Lemma depth_data_live (s:S):depth_data s ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s /\
transfer_fields s msg tx fence ev addresses.
Proof.
intros(((Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) & _) & Cache & Fields).
split;[split;[split;[exact Gr|]|exact Cache]|exact Fields].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma depth_data_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_data s ->depth_data t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep ((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(proj1 Gr)as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros;apply Keep;[assumption|lia]).
split.
- exact(registered_scan_handler_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Ms Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)Gl) Dom Byte W).
- split.
+ refine(packet_cache_message_write start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom Byte W Cold Cache);intros;now rewrite Gl.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ W _ Fields);[now rewrite Gl|].
destruct Rec as(_ & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;apply Keep;[intros E;apply(f_equal w2n)in E;repeat rewrite frame_slot_offset in E by lia;lia|
rewrite frame_slot_offset by lia;lia].
Qed.

Theorem depth_data_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_data en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_data call ->depth_data y) ->
depth_data z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_data depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_data M A R C (proj1(proj2(proj2(proj2 Seed))))
(fun s t=>depth_data_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_data_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qz35a9.

Module Qz35aa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz483 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1d0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qz9b Qz1a0 Qzc42 Qzc45 Qz96 Qzb Qz255 Qz2ef Qz26 Qzf Qzd Qz864.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz79d Qz18eb Qz505 Qza1 Qza0 Qz18d7 Qz30f Qza14 Qz258 Qz257 ProtectedGlobal Qz18fb Qz969 Qz30c Qz95a Qz17d4 Qz1e2.
Import Qz9cc Qz487 Qz987 Qz18dc.

Import Qz18fd Qz18fc Qz35a9 Qz2c9c Qz35a8 Qz35a0 Qz15 Qz136 Qz12c Qz96 Qze0d Qz12dc Qz1e3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_data_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz1d0.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_data_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz15.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_data_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t
Rec Region Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(checked_callee_tree x z f args body ls rt r P lower account_atom account_leaf 5 M _ _ _ Non
(account_writer_checked f W NC NB) Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;exact(Witness u o t At Run Out Time Prior).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
exact(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as((Gr & Ix) & (Cold & Cache) & Fields).
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs p loc sh o (proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _).
destruct(empty_account_floor (w2n h)sub t _ Mu (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run I)as(top & Top & Grow).
destruct(empty_account_alignment sub t _ Mu (ex_intro _ h(conj Ptr Al)) Run I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(full_globals_sound name _ (preserves_key_sound name 5) (function_body guestFn_acct_empty) (Check name K) sub t _ (proj1 Mu) Run). }
split.
+ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))).
+ split.
* refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_ws sub t _ (proj1 Mu) Run).
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub t bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(empty_account_high input ctxt s0 k sub t (ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Qz35aa.

Module Qz35ab.
Import Qz9b.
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
Import Qz1569 Qzdff Qzf12 Qzd7a Qz84d Qz15da Qz144a Qzd78.

Import Qz18c3 Qz18c4 Qz19f Qz1659.
Import pan_commonProps.
Import Qz18c7 Qz18c6.
Import Qz1906 Qz1905 Qze66 Qz145a Qz150a.
Definition mark_schedule (side:option bool):=
match side with Some true=>block_rows++[account_index_table]|Some false=>tx_rows|None=>message_access_rows end.
Definition mark_holder (side:option bool)(bs tx msg:word 64):=
match side with Some true=>bs|Some false=>tx|None=>msg end.
Theorem mark_keeps_peer {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool) row dst key value ret peer j kept prior:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
List.nth_error tx_rows j=Some peer ->(match in_block with Some false=>row<>peer|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
gas_cell s tx(record_offset peer)=Word(table_address kept) ->reusable_instance_ready s prior kept ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall b len a,instance_segments kept b len ->contained_word b len a ->memory t a=memory s a.
Proof.
destruct in_block as[b|].
{ destruct b;[exact(creation_set_keeps_peer s t bs tx msg fence first owns true row dst key value ret peer j kept prior)|exact(creation_set_keeps_peer s t bs tx msg fence first owns false row dst key value ret peer j kept prior)]. }
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Index Different Slot Field Kept M T K V Run.
destruct(row_binding_member s tx _ fresh peer Tx (List.nth_error_In _ _ Index))as(xs & q & ys & Eq & (_ & Sl) & _ & Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(reusable_address_unique s hp prior q kept (proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
destruct(row_binding_member s msg _ warm row Warm Member)as(pre & target & post & U & (_ & Cell) & _).
cbn[mark_holder]in Slot;rewrite Slot in Cell;injection Cell as E;subst dst.
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;right;rewrite U;apply in_elt).
assert(Distinct:table_address target<>table_address q).
{ rewrite U,app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address ((old++fresh)++pre))(map table_address post)(table_address target)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt. }
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.

intros b len a Seg Cell.
destruct Rq as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L & Len & Hi).
exact(reusable_set_segment s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi
(proj1(apart_as_segments _ _)(proj2 Gr target q It Iq Distinct) _ _ Seg) Cell).
Qed.
Theorem mark_keeps_storage {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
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
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(table_address q);split;[rewrite(block_set_names s t ret M Run) by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold root_known_empty,gas_cell in *.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem mark_keeps_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>row<>modified_account_spec|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx bound ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx bound Seed D B Field);intros item Cell Ready.
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item bound R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s bound item Ready) M T K V Run).
Qed.

Theorem mark_keeps_regions {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a).
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Slot M T K V Run.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\table_address target=dst).
{ destruct in_block as[[]|];cbn[mark_holder]in Slot.
- destruct(row_binding_member s bs _ old row Block Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite U;apply in_elt|auto].
- destruct(row_binding_member s tx _ fresh row Tx Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite U;apply in_elt|auto].
- destruct(row_binding_member s msg _ warm row Warm Member)as(pre & target & post & U & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;right;rewrite U;apply in_elt|auto]. }
destruct Selected as(target & It & <-).
destruct(proj1 Gr target It)as(Ready & Avoid);split.
- intros b len a O C;destruct(Bounds b len O)as(L & Size & Hi).
exact(reusable_set_segment s t hp target key value ret Ready Ptr Max M T K V Run b len a L Size Hi
(proj1(apart_as_segments _ _)Avoid b len O) C).
- exact(reusable_set_high s t hp target key value ret Ready Ptr Max M T K V Run).
Qed.
End Qz35ab.

Module Qz35ac.
Import Qz30f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).
Theorem mark_data (s t:S) side row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>record_offset row<>32 /\row<>modified_account_spec|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->
P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post (((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).

destruct(Post R (fun _ _ O=>or_introl O)(conj(conj Full Cat) Ix))as((New & Catalog) & Sep).
destruct(mark_keeps_regions s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep & High).
split;[split;[exact(conj(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New) Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.

pose proof New as(top & _ & _ & _ & After & Aligned & Limit & _).
destruct(returning_marked_heap_floor (function_body guestFn_htab_set) s t (w2n h) ret (proj1 M)
eq_refl eq_refl eq_refl (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(top' & Pt & Grow & _).
unfold heap_ptr_at in After;rewrite After in Pt;injection Pt as <-.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Span).
intros a Low HighA;apply(Keep (n2w 88)(w2n bs+80-88));[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(cache_regions_frame s t h top w item Ready Grow
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run) Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).

- assert(Tx:forall j,j+8<=72 ->gas_cell t tx j=gas_cell s tx j).
{ intros j J;unfold gas_cell;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->gas_cell t msg j=gas_cell s msg j).
{ intros j J;unfold gas_cell;apply(Keep fence (w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
+ split.
* exact(mark_keeps_storage s t bs tx msg fence first R side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto) MarkSlot M T K V Run Storage (Tx 32 ltac:(lia))).
* pose proof New as(top & _ & _ & _ & After & _);exists top;split;[exact After|].
apply(account_row_at_heap t bs tx msg fence first R bound top New After).
exact(mark_keeps_account_at s t bs tx msg fence first R bound side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto) MarkSlot M T K V Run Acct (Tx 16 ltac:(lia))).
+ split.
* unfold gas_cell;rewrite High;[exact Link|].
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* rewrite (Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End Qz35ac.

Module Qz35ad.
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
Import Qz81c Qz1509 Qz18ff Qz176d Qz18cb Qz18cc Qz1e64 Qz176e.
Import Qz1e65 Qz1e66 Qz1e67.
Theorem registered_warm_insertion {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong Query M T K V Run.
destruct(runtime_warm_insertion s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun (top:word 64) parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep (Packet & Heat).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
assert(Q:owned_query 20 ext key).
{ destruct Query as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(warm_directory_insertion s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I))) Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|].
refine(index_message_separation_from_rows t msg top index later _ _ BoundRows (fun r I=>proj1(proj1 NewGroup r I)) _).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qz35ad.

Module Qz35ae.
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
Import Qz9d8 Qz819.
Import Qz9d9 Qz9a9 Qz818 Qz817.
Import Qz45e Qza02.
Import Qza04 Qza05 Qza03 Qz80b Qz80c.
Import Qza06 Qza07.
Import Qza08 Qza0a.
Import Qza0b Qz81e Qz83c.
Import alignment.
Import Qz81f Qz848 Qz81b Qz1bd.
Import Qza0c Qz5b4 Qz592 Qza0d Qza0e Qz5be Qz1b6 Qz19f Qz591 Qz1c0.
Import Qza0f Qzd81 Qza12.
Lemma reusable_contents_without_free_nodes {F}(s:state 64 F)hp tab size stride arrays:
reusable_table_contents s hp tab size stride arrays ->gas_cell s tab 72=Word(n2w 0) ->
table_contents s hp tab size stride arrays.
Proof.
intros(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Balance & Range & Bounded & Shape) Zero.
assert(Empty:slots=[]).
{ destruct slots as[|slot rest];[reflexivity|].
destruct Pool as((_ & H) & _ & Valid & _);change(gas_cell s tab 72=Word slot)in H.
rewrite Zero in H;injection H as <-;inversion Valid as[|i xs (Positive & _) Rest];subst.
change(0<w2n(n2w 0:word 64)<w2n next)in Positive;change(0<0<w2n next)in Positive;lia. }
subst slots;unfold pool_balance in Balance;cbn[length N.of_nat]in Balance;rewrite N.add_0_r in Balance.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(-> & Root & _)|(Positive & root & tag & Routed)].
- change(w2n next=1)in Balance.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next),Balance;reflexivity).
subst next;left;exact(conj Lay(conj Head Root)).
- assert(Ne:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Ne in Balance.
right;exists pos,next;split;[|exact(conj Range Balance)].
split;[exact(conj Lay Head)|exists root,live,tag;auto].
Qed.
Theorem instance_ready_without_free_nodes {F}(s:state 64 F)hp row:
reusable_instance_ready s hp row ->gas_cell s(table_address row)72=Word(n2w 0) ->instance_ready s hp row.
Proof.
intros(L & Width & Wide & Live) Zero;exact(conj L(conj Width(conj Wide(reusable_contents_without_free_nodes _ _ _ _ _ _ Live Zero)))).
Qed.
End Qz35ae.

Module Qz35af.
Import Qz30f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import extra.
Import Qz988 Qz848 Qza12 Qz1e40 Qz1e43 Qz987 Qz18dc Qz80b Qzd79 Qz89e Qz84d Qz84b Qzd7b Qz1bd Qz9a7 Qzc4 Qz84f Qz257.
Import Qz1e44 Qz1e41 Qz35ac.
Import Qz35ad Qzd81 Qz35ae Qzeb6 Qz1e3b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Theorem warm_body_data (call z:S) dst actual v:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped call ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->
ordinary_warm_target call msg dst ->owned_query 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed (Bind & Free) (Fit & Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z None (Build_record_table 152 20 24 4) dst actual (n2w 1) v M Rec Sub ltac:(left;reflexivity) I Bind D K V Eval _ Seed).
intros R Inc ((Old & Cat) & Sep).
assert(Strong:forall hp row,heap_ptr_at call hp ->reusable_instance_ready call hp row ->table_address row=dst ->instance_ready call hp row).
{ intros hp row Ptr Ready Name;apply(instance_ready_without_free_nodes call hp row Ready);now rewrite Name. }
assert(Q:owned_query 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(registered_warm_insertion call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual (n2w 1)v R
(conj Old Cat) Sep
ltac:(apply Inc,Sub;left;left;left;left;auto) ltac:(apply Inc,Sub;left;left;right;auto)
ltac:(apply Inc,Sub;left;right;auto) Bind Strong Q M D K V Eval)as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog) Ix).
Qed.
End Storage.
End Qz35af.

Module Qz35b0.
Import Qz1e4b Qz1e4a.
Import Qz18db Qz1b23 Qzd7d Qz18d2 Qzd5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf43 Qze0d Qz96 Qzd9f Qza0 Qz1e3 Qz9b Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz18d6 Qz18ce Qz1773 Qz18cb Qzf20 Qz18d5 Qz15af Qz819 Qz79a Qz79c Qz799 Qz18d9 Qz12dc Qz95a Qz17d4 Qz186a Qz13fc Qz3bb Qz258 Qz1a0 Qzc42 Qzc45 Qz7a2 Qz7a3.
Import Qz7a1 Qz18da.
Import Qz505 Qz2044 Qzd Qz1a85 Qz85e Qz79d Qz256 Qzd9f Qz487 Qz1e Qz18d7 Qz2ef Qz1d0 Qza1 Qz785 Qzf Qzfe Qz1e2.

Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qzfe.global_env F (arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd (arithmetic_reader_sound 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check (arithmetic_reader 12) b=true).
{ unfold fee_entry in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "charge_state_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite <-C in Lookup.
pose proof(mapped_body x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import Qz35a9 Qz35a8 Qz35a0 Qz18e1 Qz30e8 Qz3595 Qza14.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Definition dispatch_phase (en:S) (R:word 64->N->Prop) site f x :=
(R=owns /\dispatch_outer_site site f=true) \/
(exists key top mid,R=add_interval owns key top /\dispatch_buffer_site site f=true /\
reached dispatch_body en dispatch_copy_rest mid /\reached dispatch_copy_rest mid site x /\
has_word mid(strlit "daddr")key /\aligned 3 key /\w2n key+24<=w2n top /\copied_warm_header mid ev msg).
Theorem phased_dispatch_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz1d0.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms ((Gr & Ix) & (Cold & Cache) & Fields) hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
split.
- exact(registered_scan_message_field s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span (fun k I=>Keys k(or_intror I)) Dom Byte Keep).
- split.
+ refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK (Keys _ (or_introl eq_refl)) _ Dom Byte Keep Cold Cache).
intros k [-> | ->];apply Keys;cbn;tauto.
+ refine(transfer_fields_message_write s t bs tx msg fence first addresses hp top i ev R (proj1 Gr) Reg
Ptr Top (proj1 Span) Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall (R:word 64->N->Prop) initial root extra mark,
R fence(w2n first-w2n fence) ->
reached dispatch_body en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) ->
(forall q,extra q=true ->preserves_phrase root initial (Live R) q) ->
site_invariant_check (fun q=>extra q ||dispatch_scan_leaf q)(fun q f=>outside_copy f &&mark q f)root=true ->
preserves_phrase root initial (Live R) root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(mapped_site_invariant_check root initial (Live R) _ _ root (path_mapped _ _ _ _ M Origin) Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply orb_true_iff in Test as[Pure|Store].
+ exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound q Pure s t o (proj1 Ms)Run) Dom Byte Prior).
+ pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz18d9.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz18d9.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Prior)))as(hp & os & fs & warm & Ptr & Al & Max & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs & Args & Lookup & Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx (arithmetic_reader_sound 8 f Reader vs body ls rt Lookup (set_locals ls(dec_clock x)) y o (proj1 Mx) Run) Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(quiet_call_finishes_as_return x y _ args body ls rt o (proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(alloc_call_frame x y args body ls rt ret (proj1 Mx) Enter Run)as(h & nb & Hp & _ & _ & Mem & D & B & _ & G & Top & Fit & End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as <-.
refine(Move x y Mx Prior h (heap_next h nb) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Top (aligned_heap_next h nb)
ltac:(pose proof(Fit Max);lia) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
* intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(run_memory_cell body(set_locals ls(dec_clock x))a (proj1 Mx)
(below_frame_fee_footprint x _ _ _ _ _ ev a (proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
* exact(run_memory_cell body(set_locals ls(dec_clock x))(ev+n2w 112)%w (proj1 Mx)
(separated_fee_writes x _ _ _ _ _ ev _ (proj1 Mx)Cur (message_outside_fee_words ev Rec) Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ (proj1 Mx) Enter)o y Run).
+ pose proof(entry_reached dispatch_body en site x f args body ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y (Phase site f x Visit0 Mark) Data NoCopy Here At Enter Run Good ltac:(lia) Cur
(Same x (set_locals ls(dec_clock x)) Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:preserves_phrase dispatch_body en P dispatch_alloc).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1 Prior)))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1 Prior))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_ & Cat) & Sep) & Rest);exact(conj(conj(conj Expanded Cat) Sep)Rest). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1 Prior)))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as(((Rt & Cat) & Sep) & Rest).
exact(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End Qz35b0.

Module Qz35b1.
Import Qz1e4a Qz79c Qz37d.
Import Qzd9f Qz36b Qz79d Qz1e42 Qz1e4d Qz1e54 Qz18dd Qz18de Qz18e1 Qz35b0 Qz18e0 Qz79a Qz7a1 Qz1e3b Qzeb6 Qz1e49.
Import Qz35af.
Import Qz30f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Import Qz35ab Qz1905 Qz89e Qz84d.
Import extra.
Import Qz988 Qz848 Qza12 Qz1e40 Qz1e43 Qz987 Qz18dc Qz80b Qzd79 Qz89e Qz84d Qz84b Qzd7b Qz1bd Qz9a7 Qzc4 Qz84f Qz257.
Import Qz1e44 Qz1e41 Qz35ac.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem code_mark_data x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz15.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz1d0.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & _).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some false) (Build_record_table 40 52 56 8) dst actual (n2w 1) v Mx Rec Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(split;discriminate) Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(owned_dispatch_code_set start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len (Sub b len Own)) M At KeyAt En Eval Flow Scan)).
Qed.

Theorem address_mark_data x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz987.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz1d0.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->P call ->P z.
Proof.
intros Sub Rec M Cases (key & Name & Fit & Query) En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg in
scan call ->scan z).
{ intros R Inc scan ((Old & Cat) & Sep).
assert(Q:owned_query 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b & len & O & C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(owned_dispatch_address_set x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own)) M Cases (ex_intro _ key(conj Name Q)) En Eval Flow
(conj(conj Old Cat)Sep))as(((New & Catalog) & Ix) & _).
exact(conj(conj New Catalog) Ix). }
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some false) (Build_record_table 8 20 24 32) dst actual (n2w 1) v M Rec Sub
ltac:(left;reflexivity) ltac:(split;discriminate) Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z (Some true) account_index_table dst actual (n2w 1) v M Rec Sub
ltac:(apply in_or_app;right;now left) I Slot D K V Eval Post Seed).
Qed.

Theorem read_phase_query (en u a:S) q f args p ls rt tab:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=Word msg ->
ordinary_recipient_cells en msg bs ->dispatch_phase msg addresses ev en owns q f u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer f=true ->f<>strlit "compute_jumpdests" ->calls_here q f args ->
reached dispatch_body en q u ->Qz1d0.entry_call u f args p ls rt ->
reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qz987.transaction_reads \/tab=block_reads) ->
exists key,has_word a(strlit "addr")key /\owned_query 20 owns key.
Proof.
intros M A Rec Link Cells [(_ & Outer)|(key & top & mid & Ext & Mark & Path & At & Word & Al & Size & _)] Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(scalar_frame_access en ev _ M Rec);[lia|reflexivity]).
pose proof(ordinary_creation_read_excluded en u ev msg bs q f args (proj1 M) A Dom Link Cells V Here)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:recipient_call_mark q=true)by(destruct(recipient_call_mark q);auto;discriminate).
destruct(primary_dispatch_read_key en u a ev msg bs q f args p ls rt tab (proj1 M) A Dom Link Cells V Here Primary Enter Inside Read)
as(key & Named & Lo & Hi).
exists key;split;[exact Named|refine(low_address_query bs key owns _ Lo Hi)].
apply Sub;left;apply message_prefix_region.
- rewrite Ext;exists key;exact(copied_account_set_query mid u a q f args p ls rt key top addresses tab
(proj1(path_mapped _ _ _ _ M Path)) Al Size Word At Writer Mark Here Enter Inside Read).
Qed.

Theorem warm_phase_data (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->Qz1d0.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->finish_or_error o ->
lower<=clock z ->active_child call ev ->P call ->
active_child en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_ & Outer)|(key & top & mid & Eq & Mark & Path & At & Name & Al & Size & Copied)].
{ exfalso;exact(outer_dispatch_cold q _ args W Outer Here eq_refl). }
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(delegated_read_shape q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(copied_warm_shape q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(copied_warm_preserves mid u z q key ev p ls rt o lower P (fun _=>False)
(proj1(path_mapped _ _ _ _ M Path)) Name At Warm Enter Ac Run Flow Time Seed _ (path_mapped _ _ _ _ M V) _)).
- intros s t Ms Same.
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec (path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit) T K Val Exec Old _ _).
+ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot).
+ rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.
End Qz35b1.

Module Qz35b2.
Import Qz34c Qza1 Qz869 Qz788.
Import Qz30f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qzf.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d96 Qza14 Qz9eb Qz377 Qz45f Qz1904 Qz18fe Qz190e Qz18d5 Qz18bb Qzd Qz15 Qz1e Qz1d0 Qz1dd Qz2ef Qz1a0 Qz1839 Qz819 Qzd77 Qzd80 Qzd7d.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18ea Qz18e8 Qz9cc Qz7ca Qz1847 Qz45e Qzf20 Qza2a Qz9f8 Qzd22 Qzd2e Qz1e3 Qz30f Qz487 Qzb Qz9b Qzd7f.
Import panProps.

Import Qz18e7 Qz26 Qz18d2.
Import finite_map.
Import string.
Import mlstring.
Import Qzd78 Qz18c8 Qz1906 Qz81c Qz18c4 Qz34d Qzdfe.
Import panLang.
Import Qz78f Qz18fd Qz18eb Qz18d7 Qz785 Qz489.
Import Qz1905 Qz190a Qz18c6 Qza12 Qza0c.
Local Opaque evaluate guest_table guestAst.

Import Qz2d98 Qz190a Qz1e91 Qz2d99.

Import Qz35a9 Qz35a7 Qz359c Qz1ac5 Qz1773 Qz18e6 Qze13 Qz79a Qz1dbd Qz870 Qz9f5 Qz3ba Qz136 Qz9b Qz2db8 Qz1905 Qz96 Qz1847.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_data input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=guest_table)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(path_code _ _ C _ _ Hit)as Code.
destruct(witness_flow_return s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & _).
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & Early).
assert(Order:input_nibble_order (set_clock k s0) w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read s w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
pose proof Live0 as(h0 & H & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply message_prefix_region).
pose proof(account_witness_registered_owned input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Top & Al & Lim & _ & _ & _ & _ & _ & BsT & TsT & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(witness_word_kept s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
- split;[exact Grt|].
refine(account_witness_index_separation input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa _ ltac:(lia) BT Ix Run Cut).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub (proj1 Gr))(proj2 Gr)).
- split.
+ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
exact(proj2(packet_interval (set_clock k s0) s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,s) Code eq_refl _ _ Run)
Name Keep (proj1 Gr) Cold Cache)).
+ split.
* destruct(regular_rows_older s t bs tx msg fence first owns h (proj1 Gr) Prefix Ptr Q Dom Byte (eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia) High))as(Storage & Rows).
exact(conj Storage(ex_intro _ top(conj Top(account_row_at_heap t bs tx msg fence first owns h top (proj1 Grt) Top Rows)))).
* destruct(reached_depth_record_order _ depth C To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth s _ (path_code _ _ C _ _ To)Order0 Rel)as(fp & sp & Fp & Sp & Range).
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite frame_slot_offset by lia;reflexivity).
split.
-- exact(eq_trans(witness_high_cell input ctxt s0 k en s t v nib (ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia) Ptr Max Sp ltac:(lia) U Pa Cut Bound ltac:(lia) Run) Link).
-- assert(Eq:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qz35b2.

Module Qz35b3.
Import Qz30f.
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
Import Qz1564 Qzd7f Qzd77 Qz1508 Qz1532 Qz145a Qzf0f Qza12 Qzc42 Qzc45 Qz150a Qz1459 Qzd78 Qz89e Qz1509 Qz14f9 Qzd74 Qzd79 Qz1448 Qz1457 Qz819 Qzcef Qz1a0.
Import Qzd81 Qz1568 Qzd80.
Import Qz848 Qze00 Qze01 Qze03 Qz14aa Qza0c Qzb Qz1e3 Qz1e Qzf Qzd Qz1dd Qz1d0 Qz1bd Qz12c Qz3c6 Qz847.
Import Qz13fc Qz14fe Qz14fd Qzdff Qzf20 Qzd6c Qzdee Qz14d4 Qz84d Qzd7b Qz84b Qzd75 Qz1566 Qz14ff.
Import Qz176e Qz18b8 Qz18bb Qz18bc.
Import Qz18c8 Qz18c6 Qz2ef Qza0 Qz18c5 Qz1906 Qz1901 Qz18c0 Qz1907 Qz1908 Qz1909 Qzdf4 Qz18c4 Qz81c Qzd7d Qz96 Qz9b.
Import panLang.
Import Qz190a Qz505 Qz7f8 Qz190b Qzd85 Qza1 Qzdfe Qz96.

Import Qz1e8d Qz18d2 Qz1a70 Qz1cd5 Qz1f0b Qz20f7 Qz1f5c Qz1cd1 Qz359e Qz30e8 Qz3595 Qz21cc Qzc8c Qz257 Qz190f Qz1e91 Qz192c Qzc46.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz359f Qz2d98 Qz18d5 Qz18fe Qz26 Qz130e Qz1847 Qz7ca Qz15.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz15 Qzd Qzf Qzb Qz1e Qz1d0 Qz1dd Qz1e3 Qz26 Qz45f Qz1580 Qzd02 Qz9af Qz84f Qzff3 Qz9b0 Qz157f Qz342 Qz2be Qz30f Qz348 Qze0e Qz2c4 Qz34c Qz18d5 Qz12dc Qz1774 Qz18e4 Qz18d2 Qz1518 Qze13 Qz1b8 Qz1e2 Qz95a Qzf20 Qz1773 Qz18cb Qzd80 Qz819 Qz1a0 Qz15af Qzd7d Qzd77 Qz96 Qz12c Qz2ef Qzd7f Qzd78 Qza01 Qz1839 Qz18bb Qz483 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz89e Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qzf0f Qzd7b Qz145a Qzc42.

Import Qz35a9 Qz35a7 Qz35a8 Qz1774 Qz18e4 Qze13 Qz2db8 Qz18c6 Qza0c Qz136 Qz9b.
Import Qz1e45 Qz35aa Qz18fd Qz18dc Qz30f Qz487 Qz9cc Qz18fc.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem storage_data (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W (((Tables & Cat) & Ix) &
((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)) &
((Storage & bound & Hb & Acct) & Link & Src & Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & Bind & _ & Gr & _).
set(key:=block_key_address bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:storage_key_order bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(registered_scan_scratch_frame s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M (conj Full Cat)
(or_intror(conj eq_refl(conj eq_refl Size))) Low ltac:(lia) (or_introl O) G D B W). }
destruct Frame as(New & NewCat).
split.
- split.
+ exact(conj(runtime_table_restriction t bs tx msg fence first R owns (fun _ _ O=>or_introl O) New) NewCat).
+ refine(storage_key_index_separation s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix
Ord Size G D B W).
exact(conj(runtime_table_restriction s bs tx msg fence first owns _ Sub Tables) Cat).
- split.
+ destruct Live0 as(h0 & H & Al & Cap & From & Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Span & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:live_cache t w item).
{ exists h;split;[unfold heap_ptr_at;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(cache_regions_frame s t h h w item Ready (N.le_refl _) ltac:(now rewrite G) D B _).
intros b len a Reg C;apply W;unfold contained_word in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg);[left|right];lia]. }
split.
* exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
* exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
+ split.
* split.
-- refine(carried_storage_before s t tx fence Storage D ltac:(now rewrite G) _);intros;apply W;right;lia.
-- exists bound;split;[unfold heap_ptr_at;now rewrite G|].
apply(creation_account_row_frame s t tx bound Acct D B).
++ unfold gas_cell;apply W;right;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
++ intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Bind Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Avoid).
assert(Same:q=r).
{ apply(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
* assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->gas_cell t a j=gas_cell s a j).
{ intros;unfold gas_cell;apply W;right;rewrite frame_slot_offset by lia;lia. }
destruct Rec as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite (Eq ev 112 ltac:(lia) ltac:(lia)),(Eq msg 16 ltac:(lia) ltac:(lia)),(Eq msg 32 ltac:(lia) ltac:(lia));auto.
Qed.

Definition read_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz1d0.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_data_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
read_set_sites lower body call ->
account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & tab & ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(reached_trans _ _ _ _ _ _ At Visit))as(bs0 & Name & Key).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.
End Qz35b3.

Module Qz35b4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18e1 Qz483 Qzaf Qz2ca Qz4db Qz867 Qz4a1 Qz49f Qz49e Qzb0 Qz1d0 Qz1e Qz785 Qzf20 Qz18d5 Qz15af Qz819 Qz18ce Qz1773 Qz18cb Qz9b Qz1a0 Qzc42 Qzc45 Qz96 Qzb Qz255 Qz2ef Qz26 Qzf Qzd Qz864.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a9 Qz35a8 Qz35a0 Qz876 Qz79a Qz1e3 Qz30f Qzc4 Qz136 Qz12c Qzdfe Qze0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz1d0.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow ((Gr & Ix) & (Cold & Cache) & Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))
as((fp & sp & Fp & Sp & Range & Upper) & (h & fp0 & sp0 & (_ & Fp0 & Sp0) & _ & _ & Floor & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 Mx) Eval). }
destruct(bitmap_call_length x z args body ls rt v Mx Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 Mx) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
pose proof(proj1 Gr)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Top:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(registered_scan_handler_field call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) _ D B W).
intros k [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+ refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al (conj(N.le_refl _)Max) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B W Cold Cache).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* intros k [-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+ refine(transfer_fields_message_write call z bs tx msg fence first addresses hp hp 48 ev owns (proj1 Gr) Region
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ W _ Fields).
* rewrite G,FLOOKUP_UPDATE;reflexivity.
* unfold gas_cell;apply Keep;right;lia.
Qed.
End Dispatch.
End Qz35b4.

Module Qz35b5.
Import Qza1.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz788 Qz190f Qz1cfd Qz1b78 Qz2daa Qz12dc Qzd7d Qz13c3 Qz45e Qz96 Qz136 Qz2dba Qz2dbc Qz13c4 Qzc4 Qze0d Qzd9f Qz26 Qzd6c Qz377 Qz483 Qz1e Qz959 Qz869 Qz2ef Qz7ca Qz36b Qz81c Qzd78 Qz95a Qz375 Qz118d Qz1dd Qz30f Qz1d0 Qz2db7 Qza0 Qz1a8b Qz35a1 Qz35a2 Qz190a Qz18bb Qz18c0 Qz1b47 Qz18d5 Qz2db8 Qz2db9 Qz1c5e Qz1e3 Qzf Qz819 Qz15 Qz1a0 Qzdfe Qz13c7 Qz1e2 Qz1b46 Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz359e Qz35a6 Qz30e8 Qz192c Qz1e91 Qz1f0b Qzd80 Qzf20 Qza0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.


Import Qz35a7 Qz18c6 Qz18c4 Qz1869 Qz80b Qzd7b Qz1905 Qz1a0 Qz9b.
Import alignment.
Import lemmas.

Theorem transfer_fields_first (s en after:S) bs pl rows n bo arr tx log buf msg fence first packet stop h
frame sender target (owns:word 64->N->Prop):
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
cold_message_rows s bs tx fence ->storage_before s tx fence ->
gas_cell s msg 16=Word sender ->aligned 3 sender ->owns sender 24 ->
gas_cell s msg 32=Word target ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->runtime_tables_owning en bs tx msg fence first owns ->
table_heap_frame en after h h ->gas_cell after frame 112=Word msg ->
transfer_fields after msg tx fence frame owns.
Proof.
intros (world & item & _ & _ & _ & _ & G) Cold Storage Sender Al Owned Dest Low High Sub Heap Tables HF Link.
pose proof(table_heap_before _ _ _ _ Heap)as Ptr.
assert(Rows:commit_rows s tx fence).
{ split;[exact Storage|exists packet;split;[exact Ptr|]].
exact(account_row_at_heap s bs tx msg fence first _ fence packet G Ptr
(warmed_creation_account_row s bs tx fence Cold)). }
pose proof(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)as Prefix.
pose proof(commit_rows_heap_frame s en bs tx msg fence first _ packet stop G (or_introl Prefix) Heap Rows)as Next.
split;[exact(commit_rows_heap_frame en after bs tx msg fence first owns h h Tables (Sub _ _ Prefix) HF Next)|].
pose proof G as(h0 & _ & _ & _ & P & _ & _ & _ & _ & _ & MG & FH & _).
pose proof(eq_trans(eq_sym P)Ptr)as E;injection E as ->.
pose proof Tables as(h1 & _ & _ & _ & P1 & _ & _ & BT & _ & _ & MF & F1 & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(eq_trans(eq_sym P1)(table_heap_before _ _ _ _ HF))as E1;injection E1 as ->.
assert(Keep:forall off,off<=32 ->gas_cell after msg off=gas_cell s msg off).
{ intros off Bound;unfold gas_cell;rewrite(table_older_words _ _ _ _ HF);[apply(table_older_words _ _ _ _ Heap)|];
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[exact Link|split].
- exists sender;rewrite Keep by lia;split;[exact Sender|].
pose proof(Fit sender 24 Owned);pose proof(w2n_lt h).
split;[lia|intros a(j & J & ->);exists sender,24;split;[exact Owned|]].
unfold contained_word;rewrite(query_cell_address sender 20 j)by lia.
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n sender)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n sender+j)8 ltac:(lia));pose proof(N.mod_lt(w2n sender+j)8 ltac:(lia));lia.
- exists target;rewrite Keep by lia;split;[exact Dest|].
pose proof(w2n_lt tx);split;[lia|intros a A].
destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf) tx target 20
ltac:(unfold sourceBase in Low;lia) High ltac:(lia) a A)as(b & len & R & C).
exists b,len;exact(conj(Sub b len(or_introl R))C).
Qed.

Lemma transfer_fields_same (s t:S) bs tx msg fence first frame owns (extra:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first extra ->extra(n2w 88)(w2n bs+80-88) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros Group Prefix Same Dom Byte (Rows & Link & Src & Dst).
pose proof(f_equal fst Same:memory t=memory s)as Mem.
pose proof(f_equal snd Same:globals t=globals s)as Gl.
pose proof Group as(h & _ & _ & _ & Ptr & A & Cap & _).
split.
- refine(commit_rows_heap_frame s t bs tx msg fence first extra h h Group Prefix _ Rows).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem].
- unfold gas_cell in *;rewrite Mem;auto.
Qed.
End Qz35b5.

Module Qz35b6.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz23ba Qz21d9 Qz21d7 Qzd6e Qz12c Qzd Qz257 Qz118c Qz9af Qz1eda Qz1e Qz1d0 Qza1 Qz196e Qz1a68 Qzf Qz1197 Qz982 Qz1a0 Qz89e.
Import Qz2ef Qz26 Qzd77 Qz23fb Qz23fc Qz1a70 Qz136 Qz483 Qz7ca Qz375 Qza0 Qz30f Qz1e3 Qz15 Qze0d Qzd9f.
Import Qz23fd Qz2200 Qz2202 Qz13c3 Qz258 Qz1ac2 Qz1af3 Qzdfe Qz96.
Import Qz23fe Qze14 Qz786 Qz1ba5 Qz1b4a Qz1c5e Qzda0 Qz13c4 Qz1dd Qz12dc Qz95a Qz959 Qz125c Qz489.
Import Qz2dff Qzf38 Qz2dfc Qza12.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_emitter_site input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first (a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start prologue p ->frame_record child ->
scratchStart<=w2n floor ->fresh_logs_above p child floor ->
evaluate(prologue,p)=(r,z) ->lower<=clock z ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
linked_prologue_writer p lower child rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "emit_transfer_log").
Proof.
intros D start Root Fr Lo Fresh Run Time Protect site args x body ls rt v y Here At Enter Body Good Low Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u arg bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u arg bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At))as C.
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args body ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(Fn:body=function_body guestFn_emit_transfer_log)by(rewrite(Qz125c.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(linked_start_emitter input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr Lo F
(linked_frame_transfer x (set_locals ls(dec_clock x)) child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev) Body).
Qed.
End Qz35b6.

Module Qz35b7.
Import Qz34db Qz34bf Qz1cd1 Qz13fa Qz13fc Qz18bb Qzd80.
Import Qz31d4 Qz3169.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz23ba Qz2403 Qz2629 Qz23fd Qz261a Qzd77 Qz309 Qz257 Qz125c Qz45f Qz12dc Qz45e Qz136 Qzd9f Qz26 Qz30a Qzd6c Qz465 Qz1e Qz78f Qz1b7c Qz375 Qz1dd Qz30f Qz1d0 Qz489 Qz30e6 Qz31d6 Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Import Qz31d4 Qz3169.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz23ba Qz2200 Qz2202 Qz2629 Qz23fe Qz23fd Qz2400 Qzd77 Qze14 Qzd Qz257 Qz125c Qz12dc Qz13c3 Qz96 Qz136 Qz13c4 Qzd9f Qz26 Qzd6c Qz483 Qz1e Qz2ef Qz95a Qz1b4a Qz786 Qz375 Qz1ba5 Qz1dd Qz30f Qz1d0 Qz489 Qza1 Qz30e6 Qz31ca Qz31d6 Qz1c5e Qz1e3 Qzf Qz1197 Qz15 Qzda0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import Qzdfe Qz1a0 Qz9b.
Theorem cache_emit_frame input ctxt s0 k (x y:S) child floor rv hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
heap_ptr_at x hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
exists top,table_heap_frame x y hp top /\
(forall key,List.In key [strlit "ws";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals y)key=FLOOKUP(globals x)key).
Proof.
intros D start M Reach Fr Ev Lo Fresh Ptr Al Lim Run.
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Below.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(All:forall key,List.In key storage_globals ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(run_keeps_key _ _ Cl (function_body guestFn_emit_transfer_log,x) (proj1 Mx) Em _ _ Run)).
exists top;split.
- constructor;try assumption;apply All;cbn;tauto.
- intros name [<-|[<-|[<-|[]]]].
+ apply All;cbn;tauto.
+ refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
+ refine(run_keeps_key (builder_index_name false) after_builder_name _ (function_body guestFn_emit_transfer_log,x) (proj1 Mx) _ _ _ Run);vm_compute;reflexivity.
Qed.
End Qz35b7.

Module Qz35b8.
Import Qz1f77 Qzda0.
Import Qzb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c64 Qz2d4 Qzf02 Qz9c Qz96 Qz483 Qz2d0 Qzd9f Qz1029 Qz95b Qz1e3 Qz97d Qz955 Qz18e.
Import Qz1c65 Qz1b97 Qz16d1 Qz78f Qz257 Qz37d Qz255 Qz125c.
Import Qz1b3b Qz341 Qz1e2 Qz1c63 Qz1ee3.
Import Qz362.
Import Qzf68.
Import Qz12c Qzd Qz2e6 Qz136 Qzc4 Qz1ba0 Qz7ca Qz375 Qz1c62 Qz1ee8 Qz1dd Qz1d0 Qza0 Qz312 Qz37b Qzf Qz15 Qz13c7 Qz95e Qz787 Qz1ee9.
Import Qz1eea Qz1b40 Qz1b3f Qz782 Qz791 Qz3ba Qz4f8 Qz13c3 Qz13c4 Qz876 Qz1b41 Qz31a0 Qze6e Qz79a Qz1e Qz26 Qz2ef Qz30f Qz13cc.
Import Qzda0 Qzee1 Qz1cb9.
Import Qz1b4a Qz788.
Import Base.
Import panLang.
Import SourceSemantics.
Import Qz1ac0 Qzd Qz1ed1 Qzb Qz45e Qz26 Qz1ed4 Qz1ed6 Qz1eda Qzd6c Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz95a Qz1191 Qz1dd Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz84f Qz1e2 Qz1ede.
Import Qz1abb Qz1ee2 Qz12c Qz136 Qz36b Qzd9f Qz375 Qz1ee3 Qz1b4a Qz202 Qz12dc Qz788 Qz1ee4 Qz9cc Qza1.
Import Parameters.
Import extra.
Import Qz12ca Qz118d Qze0d.
Import Qz1ee8 Qz1b41 Qz31a0 Qz13cc.
Import Qz1ca6 Qz1eeb Qz861 Qz860 Qz85f Qz12dc Qz255 Qz85c Qz85b Qz85e Qz85a Qzb4 Qz45f.

Import Qz1eec.
Import Qz2008 Qz95e Qz95d.
Import Qz95a Qz1c61 Qz1b4d Qz1b49 Qz16db Qz2e6 Qz787 Qz16ca Qz959 Qzfe8 Qz957 Qz248 Qz13c7 Qz1b4c Qz7ca Qz87a Qz312 Qz37b Qz788 Qz782.
Import Qza0 Qz95b.
Import Qz13c3 Qz1029.
Import Qz1b83 Qz1c63 Qz1c5e Qz786 Qz13c4 Qz96 Qz1b4a Qzd9f Qz1e.
Import Qz1b3b Qz362 Qz2d0 Qz953 Qz9c Qza14 Qz6f.
Import Qz785 Qz489 Qza1 Qz375 Qz4bc Qz15 Qz1d0 Qz1dd Qzf Qzd Qz30f Qz1e3 Qz483 Qz487 Qz78f Qz1b97 Qz1ba0 Qz136 Qz257 Qz37d.
Import Qzc4 Qzee1 Qz12c Qz1cb8.
Import Qz200a Qz2011.
Import Qz16d1.
Import list.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz37d Qz257 Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e3 Qz1257 Qz3c6 Qzfe8 SiteEm.
Import Qz1b97 Qz200a Qz200b Qz200c Qz200d Qz200e Qz200f.
Import Qz1ba0 Qz96.
Import Qz1c62 Qz1c64 Qz2012 Qz2010 Qz1b4a Qz1eec Qz13c7 Qz13c4.
Import Qz35b6 Qz2dfc Qz2e0e Qza12 Qzd77.
Import Qz32e0 Qz35b7 Qz359d Qz1f62 Qz34de Qz1c5e Qzda0 Qz125c Qz483 Qzdfe Qz1a0 Qz9b Qz13fc Qz31bc Qz31bd.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem launched_cache_emitter input ctxt s0 k cut x en r fin ev rec (Reg:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start cut ->saved_pair_words Qz15.entry_call start cut ->
payment_seeds start cut ->
cut<=clock x ->reached Qz15.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qz15.entry_call start prologue en ->state_frame en=state_frame x ->
evaluate(prologue,en)=(r,fin) ->finish_or_error r ->cut<=clock fin ->
(forall s,Reg s ->exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall s t hp top,mapped s ->table_heap_frame s t hp top ->
(forall key,List.In key [strlit "ws";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->
cache_prologue_writer Reg en cut (strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run Flow TimeFin Hp Heap.
destruct(Seeds cut (N.le_refl _))as(Setters & Auth & Raw & _).

assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(prepared_message_root_exited input ctxt s0 k x cut D U P (setter_tables_next _ _ Setters) (proj1 Auth) Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=guest_table)by exact(path_code _ _ C0 _ _ Site).
destruct(prepared_fresh_log_outcomes_exited input ctxt s0 k x cut D U P (setter_tables_next _ _ Setters) (proj1 Auth) Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply frame_address;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:fresh_logs_above en ev(rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(timed_prepared_scratch_cap start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(gas_cell en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->transfer_call_frame en cell).
{ intros cell Later.
destruct(classic(quiet_transfer en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(prologue_domains en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _ (quiet_excludes_move_ether en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->scratch_order(w2n w)(globals en) ->transfer_call_frame en w).
{ exact(Raw x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:fresh_logs_above caller ev (rec+n2w 16)%w).
{ apply(fresh_log_fields_memory_frame en caller ev _ Fr FreshEn).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k en caller site w cut D Site _ _ Hit (ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(path_code _ _ Ce _ _ Hit)as C.
assert(A:active_child caller ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(quiet_call_finishes_as_return caller y (strlit "emit_transfer_log") args body ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:body=function_body guestFn_emit_transfer_log)by(rewrite(Qz125c.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp & PtrH & Al & Cap).
destruct(cache_emit_frame input ctxt s0 k _ y ev (rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia) F PtrH Al Cap Body)as(top & Framed & Names).
exact(Heap _ _ hp top (path_mapped _ _ _ _ M Reach) Framed Names Init).
Qed.
End Qz35b8.

Module Qz35b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzb Qz96 Qz136 Qzd9f Qz1e Qz15a1 Qz3ba Qz7ca Qze16 Qz1d0 Qz1a8a Qz196e Qzf20 Qz15 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate.

Theorem payment_matched_handler {F}(start h t:state 64 F) lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns fence (w2n first-w2n fence) ->
runtime_tables_owning h bs tx msg fence first owns ->
caller_table_links h ->caller_table_links t.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat.
destruct(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Heat as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & Low & MsgEnd & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(payment_links_interval h t bs tx msg fence first hp hp owns fence (w2n first-w2n fence)
Heat Ptr Top (N.le_refl _) (N.le_refl _) (or_introl Region) _ _ Dom Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;apply Words.
+ change(w2n hp<=scratchStart)in High;lia.
+ intros ->;rewrite frame_slot_offset in Off by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz35b9.

Module Qz35ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz13fc Qz12c Qze9e Qzb Qzd7d Qz176e Qz26 Qz18cb Qz1e Qz9f5 Qz18dd Qz1e3a Qz2ef Qz7ca Qz1589 Qz1d0 Qz349c Qz1a8a Qz18bb Qz18c0 Qz1e34 Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz15 Qz9f4 Qz1a0 Qzdfe Qz1e3b Qz18b3 Qz1869.
Open Scope N_scope.

Definition payment_child_context {F}(after:state 64 F) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns :=
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation after msg) /\
w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg /\(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) /\
ordinary_recipient_cells after msg bs /\bounded_warm_target after msg stop.

Definition payment_open_tail {F}(start:state 64 F) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) :=
forall after last frame packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz15.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
payment_child_context after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
registered last ->caller_table_links after ->caller_table_links last.

Theorem payment_open_links input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first base watch,
(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->warmed_message_tables site msg fence first ->ordinary_recipient_cells site msg bs ->

payment_open_tail start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->
payment_process_links start lower bo arr pl rows n bs ws (set_locals ls(dec_clock site)) msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch ArrTx Seed Warm Recipient Tail en mid frame packet stop owns registered
Origin Root Run Cut Name MsgEnd Span Prefix SavedKeys (Group & Catalog) Final Links.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & _ & Room & First &
_ & _ & _ & _ & _ & _ & _ & Fits).
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(process_heap_after_open input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia) Ptr Align High Run Cut)
as(after & last & Visit & Exec & Time & Exit & Cur & (Child & Named) & Layout & Saved & Link & Low & Frame & Keys & Handles).
assert(OriginAfter:wrapper_packet_origin start lower process_child_tail after msg packet).
{ destruct Origin as(originSite & originLs & ret & R & E & V & T & Local & Heap & To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(registered_table_heap_frame en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog) PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(AfterLinks:caller_table_links after).
{ destruct Frame as[H T A S B G Dom Byte Keep].
refine(payment_links_packet en after bs tx msg fence first hp hp owns hp 0 Group H T
(N.le_refl _) ltac:(lia) (or_intror eq_refl) B G Dom Byte _ Links).
intros x Bound _;exact(Keep x Bound). }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Prefix;constructor;assumption).
assert(Names2:forall key,List.In key [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key [<-|[<-|[]]];apply Keys;cbn;tauto. }
destruct(wrapper_scan_after_open site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame (fun key I=>SavedKeys key (or_intror(or_intror I))) Names2 (proj1 After) PacketOwned)as(Scan & Pl & Bo).
pose proof(ordinary_recipient_cells_frame site en msg bs packet stop Recipient SiteFrame MsgEnd)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold heap_ptr_at in HpStop,Before;rewrite HpStop in Before;injection Before as <-.
pose proof(ordinary_recipient_cells_frame en after msg bs stop stop InEn Frame ltac:(lia))as InAfter.
pose proof(warmed_free_head site msg fence first packet Warm (table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(bounded_warm_target_frame site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(bounded_warm_target_frame en after msg stop stop EntryHead Frame)as AfterHead.
apply(caller_table_links_frame last mid Exit).
refine(Tail after last frame packet stop OriginAfter
(reached_trans _ _ _ _ _ _ Root Visit) Exec Time Cur Child Named Layout Saved Link
(Handles(runtime_access_handles en bs tx msg fence first owns Group)) MsgEnd Span After (conj Scan(conj Pl(conj Bo(conj ArrTx(conj InAfter AfterHead))))) _ AfterLinks).
exact(registered_message_frame mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Exit) Final).
Qed.
End Qz35ba.

Module Qz35bb.
Import Qz34bc Qz34bf Qz3302 Qz2ef.
Import Qz31d4 Qz3169.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz1cd1 Qzd Qz257 Qz2e8 Qz361 Qz37d Qz96 Qz2d0 Qz136 Qzd9f Qzd6c Qz377 Qz483 Qz1e Qz375 Qz1d0 Qza0 Qz31cf Qz30e6 Qz31ca Qz31d6 Qz13fd Qzf Qz1b32 Qz1b3b Qz374 Qz1a0.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1574 Qz258 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis same_step:forall x y,state_frame y=state_frame x ->Step x ->Step y.
Hypothesis step_heap:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k (strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma cache_start_from_prologue (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(same_step z before S0 (Keep en z _ Site Entry B Logic.I)).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_catalog_footprint st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
apply(same_step u before Res).
refine(step_heap st u Mst D Byte _ (fun a Bound=>Words a ltac:(lia))
(same_step z st Hst (Keep en z _ Site Entry B eq_refl))).
intros k [<-|K].
+ exact(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 5) exception_fn
ltac:(vm_compute;reflexivity) st u _ (proj1 Mst) Hand).
+ apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R & Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(same_step last t End).
refine(step_heap before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(state_frame before)).
destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
rewrite Res;apply(mapped_preserved _ _ _ _ Hand).
change(mapped(state_frame handler));rewrite S0;exact(mapped_preserved _ _ _ _ B Men).
Qed.
End Start.
End Qz35bb.

Module Qz35bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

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


Import Qz3595 Qz15a1 Qz2dbf.
Local Definition handler_cache_keys:=map strlit ["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_cache_return (start h t:S) lower child msg rv bs arr tx fence first packet:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run
(world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables).
destruct(matched_handler_footprint start h t lower child msg rv handler_cache_keys handler_cache_keys_ok
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame h t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame h t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit h hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame h t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.
End Qz35bc.

Module Qz35bd.
Import Qz1e4b Qz7a1.
Import Qz18dd Qz1e54.
Import Qz35af Qz1e3b.
Import Qz1e45 Qz35b1 Qz987 Qz81c.
Import Qz35b2 Qz18dc.
Import Qz35b3 Qzd80 Qzd77 Qza01.
Import Qz35aa.
Import Qz35b4 Qzed0 Qz9f5 Qz876 Qz45f Qz1e33 Qz96.
Import Qz12dc.
Import Qz35b0 Qz79d Qz85b Qzde1 Qz37d Qz1e2 Qz257.
Import Qz30f.
Import Qz35a9 Qz18ce Qz1773 Qz18cb Qz791 Qz1d0 Qz489 Qz4f8 Qze8f.
Import Qzea3 Qz79a.
Import Qz35b5 Qz192c.
Import Qz35a7.
Import Qz359e.
Import Qz35a6 Qz190f.

Import Qz312 Qz32e0 Qz35b8 Qz13fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18b7 Qz12c Qzd Qz4f8 Qz258 Qze9e Qzb Qzed2 Qz45f Qzd7d Qze0d Qz176e Qzd9f Qz26 Qz18cb Qz1e Qz2c4 Qz3ba Qz9f5 Qz1e3d Qz2ef Qz7ca Qz36b Qze8f Qze16 Qz3bb Qz1574 Qz1572 Qzda3 Qz1d0 Qza14 Qza0 Qza1 Qz35b9 Qz35ba Qz1a8a Qz1e39 Qz18bb Qz18c0 Qz1e32 Qz18ce Qz1773 Qz18d5 Qz1e33 Qz34c Qz1e3 Qzf20 Qz1e37 Qzf Qz15 Qz9f4 Qz1a0 Qzdfe Qz209 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz35a4 Qz3596 Qz3595 Qz30e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359d Qz35bb Qz483 Qz375 Qz35bc Qz819 Qz136.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_cache_same (s t:S):
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte ((Group & Cat) & Cold & Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat) Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl) Cold Cache).
Qed.

Lemma live_child_older:
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k (strlit "ws"::startup_catalog_keys) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem ((Group & Cat) & Cold & Cache).
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M
(conj Group Cat) Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr
(Keys _ (or_introl eq_refl)) Cold Cache).
Qed.

Lemma fields_same (s t:S) frame:
live_child_cache s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_ & (world & item & _ & _ & _ & _ & Group) & _).
exact(transfer_fields_same s t bs tx msg fence first frame owns _ Group
(or_introl(message_prefix_region _ _ _ _ _ _ _ _ _ _ _))).
Qed.

Definition prepared_cache_sites (post:S) (frame:word 64):=
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Done finish).

Lemma live_child_frame (x y:S):
state_frame y=state_frame x ->live_child_cache x -> live_child_cache y.
Proof.
intros Frame (Reg & Cold & Cache).
exact(conj(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg)
(conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold)
(process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.

Theorem prepared_post_return (Post:S->Prop) input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz15.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev (Reg & Cold & Cache) Fields PostFrame DriveSite.
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)
D)as Step.
rewrite <-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & Link & Geometry & Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells)) Cold Cache)as(CL & PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(reached_trans _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(quiet_system_message en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp & os & fs & ws0 & Ptr & Align & High & _).
destruct(quiet_start_heap_frame en mid frame rec rv hp (strlit "ws"::startup_catalog_keys)
ltac:(vm_compute;reflexivity) ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed & K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _ (or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm & Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm)
(process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
refine(cache_start_from_prologue live_child_cache live_child_frame (live_child_older Owned Room)
en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(reached_return_time _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:active_child u frame).
{ unfold active_child;rewrite(f_equal (@globals 64 _) Same:globals u=globals en);exact EvEn. }
assert(Slot:gas_cell u frame 112=gas_cell post frame 112).
{ exact(eq_trans(f_equal(fun z=>gas_cell z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
post launch u h frame (conj Reg(conj Cold Cache)) HF (eq_trans Same In) Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u frame lower (path_mapped _ _ _ _ Me Site) ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Earlier (reached_trans _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u lower D Eq U P (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site) O
(fun z0 R=>JournalAt z0 (reached_trans _ _ _ _ _ _ AtStart (reached_trans _ _ _ _ _ _ Site R)))
Geo (path_mapped _ _ _ _ Me Site) Owned Room Reads)as Move.
pose proof Geo as(BL & LB & BA & AT & ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u frame lower D)as StepDispatch.
rewrite <-Eq in StepDispatch.
pose proof(StepDispatch (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site)
ActiveU Fr ltac:(lia) ArrLo)as Dispatch.
refine(cache_prologue_from_writers live_child_cache u z r lower _ (path_mapped _ _ _ _ Me Site)
LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+ intros x y Mx (Gl & Dom & Byte & Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+ assert(Tlaunch:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(process_launch_tail,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite <-(f_equal (@globals 64 _) In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-(f_equal (@globals 64 _) In:globals en=globals launch);exact Name).
pose proof(launched_cache_emitter input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite <-Eq in Emit.
refine(Emit U P Seeds Tlaunch (reached_trans _ _ _ _ _ _ Root Visit) Evx Curx
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtStart) Site) (eq_trans Same In)
Body Finished ltac:(lia) _ _).
* intros y ((Group & _) & _).
destruct Group as(hp & os & fs & ws0 & Ptr & Align & High & _);exists hp;auto.
* intros x y hp top Mx Framed Keys (Registered & ColdX & CacheX).
split.
-- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _ (or_introl eq_refl)) ColdX CacheX).
Qed.

Theorem prepared_cache_return input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz15.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return (fun x=>Done x) input ctxt s0 k post last frame
D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields
(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet) Sites).
Qed.

Definition prepared_data (s:S) frame (raised:bool):=
live_child_cache s /\(raised=false ->transfer_fields s msg tx fence frame owns).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).
Definition depth_cache_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz1d0.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body en ->
active_child en frame ->Data frame en ->
ordinary_recipient_cells en msg bs /\
forall gate,reached dispatch_body en dispatch_alloc gate ->Data frame gate ->dispatch_warm_header gate frame msg).

Lemma depth_cache_return input ctxt s0 k (after depth finish:S) frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz15.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
evaluate(depth_prepare,depth)=(preparation_outcome raised v,finish) ->
lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->
owns fence(w2n first-w2n fence) ->Scan depth ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order (Auth & Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:finish_or_error(preparation_outcome raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)
as(G & Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
depth finish _ M Ev Rec Cells (conj Scan0(conj (proj2 L) F)) Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te site (proj1 M) Ev Dom (proj1(proj2 F)) Env Zero Visit)as Bad.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient & Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2 Data0)))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz987.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz987.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2 Data0)))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

Definition child_cache_sites (after last:S) (frame:word 64):=
depth_cache_sites after frame /\
(forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->prepared_cache_sites post frame) /\
(forall handler done,reached process_child_tail after prep_handler handler ->
evaluate(prep_handler,handler)=(Some(panSem.Return(ValWord frame)),done) ->
lower<=clock done ->has_word handler(strlit "msg")msg ->active_child handler frame ->
saved_reservoir after handler msg ->~snapshot_matches handler ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->live_child_cache handler ->
forall depth finish v,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth frame ->frame_record frame ->handler_frame_cells frame ->
Data frame depth ->evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->Done done).

Theorem child_cache_return input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached Qz15.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
mapped after ->has_word after(strlit "msg")msg ->active_child after frame ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT (DepthSite & PreparedSites & HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached process_child_tail after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex0 & C & N & Hp & Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp (reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O (fun z R=>JournalAt z (reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live Inputs (PreparedSites post To Ev Ac Live)). }
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(child_cache_same after post Owned Room Ma Same (reached_domain _ _ _ _ At)
(Qze0d.reached_byte_order _ _ _ _ At) Initial).
+ exact(fields_same after post frame Initial Same (reached_domain _ _ _ _ At)
(Qze0d.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qze0d.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w).
{ intros en Hit.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(opened_slot_order_at_dispatch start after depth en lower frame _ M0 _ Up Pp
(reached_trans _ _ _ _ _ _ Root Prep) _ Layout0 To Eq Hit _).
- rewrite Init;exact(Qz45f.declaration_base _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_ & High & _);change(w2n frame+280<=2965299200)in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold creation_journal_bounds in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early (proj1(proj2(proj2(proj2 Geo)))) U P BA (proj2(proj2(proj2(proj2 Geo)))) AB BT Layout0 Active Md Depth Eq Body ltac:(lia)
(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same after depth frame Initial Eq Dom Byte Fields) Region
(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte Region ScanInit) Order DepthSite)as(Gf & Ff).
assert(Live:active_child finish frame).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(L:active_child handler frame)by(unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(snapshot_matches handler))as[Yes|No].
* destruct(raised_transaction_cut _ _ _ U P)as(Up & Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M _ Up Sp (reached_trans _ _ _ _ _ _ Root Entry) _ Rec L N Yes Handler (proj2(proj2 Current))).
-- rewrite Init;exact(declaration_base _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
* assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact Active|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia) N L SavedBank No Auth Current depth finish v
Depth Eq Md _ Rec _ _ Body ltac:(lia) Same Order).
-- unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte Region ScanInit)
(conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial))
(fields_same after depth frame Initial Eq Dom Byte Fields))).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(child_cache_same finish post Owned Room (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze0d.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
refine(fields_same finish post frame Gf Same _ _ (Ff eq_refl)).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qze0d.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Qz35bd.

Module Qz35be.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma cache_root_finish (s t:S):
mapped s ->evaluate(root_finish,s)=(None,t) ->G s ->G t.
Proof.
intros M Run (Reg & Cold & Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap
(Keys (strlit "ws") eq_refl) Cold Cache).
Qed.

Theorem ordinary_cache_active (s t:S) rv:
mapped s ->G s ->(~settled_root_entry s ->~matched_empty_root s ->Done t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(source_work_total statement_steps driver s)as(k & Work).
destruct(classic(settled_root_entry s))as[Stopped|More].
{ destruct(proj2(finished_root_result s t rv k M Stopped Run Work))as[E|(ep & fin & E & Root & Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(state_frame ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root (Same s ep E Initial))))). }
destruct(classic(matched_empty_root s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(matched_empty_root_driver s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body (Re & Cold & Cache).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+ refine(registered_table_heap_frame en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (exception_fn,en) (proj1 Me) eq_refl _ _ Body) Cold Cache).
Qed.
End Driver.
End Qz35be.

Module Qz35bf.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1d0 Qz15.

Open Scope N_scope.

(* A timeout in any dynamically reached subprogram must also time out the
   enclosing program.  This is the backwards half of [child_exit_clock]. *)
Lemma child_timeout_propagates {F} p (s : state 64 F) q (u : state 64 F) t :
child_run p s q u ->
evaluate (q,u) = (Some panSem.TimeOut,t) ->
fst (evaluate (p,s)) = Some panSem.TimeOut.
Proof.
intros Edge; destruct Edge; intro Timeout.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H, H0.
change (evaluate (p,set_locals (locals s |+ (x,val)) s) =
(Some panSem.TimeOut,t)) in Timeout.
rewrite (proj2 (bool_decide_spec _) eq_refl). rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
assert (Fix : fix_clock s (None,u) = (None,u)) by (rewrite <- H; apply fix_clock_evaluate).
rewrite Fix, Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
cbn [ValWord] in *.
change (evaluate (if negb (bool_decide (w = n2w 0)) then p else q,s) =
(Some panSem.TimeOut,t)) in Timeout.
destruct (negb (bool_decide (w = n2w 0))); rewrite Timeout; reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite Timeout. reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
cbn [ValWord].
destruct (negb (bool_decide (w = n2w 0))) eqn:Nonzero; [|apply negb_false_iff in Nonzero; apply bool_decide_spec in Nonzero; contradiction].
rewrite (proj2 (N.eqb_neq _ _) H1), fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite H.
cbn [ValWord].
destruct (negb (bool_decide (w = n2w 0))) eqn:Nonzero; [|apply negb_false_iff in Nonzero; apply bool_decide_spec in Nonzero; contradiction].
rewrite (proj2 (N.eqb_neq _ _) H1), H2.
assert (Fix : fix_clock (dec_clock s) (r,u) = (r,u)) by (rewrite <- H2; apply fix_clock_evaluate).
rewrite Fix. destruct H3 as [E|E]; rewrite E; rewrite Timeout; reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite H0. rewrite H1, H2.
destruct (is_valid_value s Local key exn) eqn:Valid; [|discriminate].
rewrite (proj2 (bool_decide_spec _) eq_refl), (proj2 (bool_decide_spec _) eq_refl), Timeout. reflexivity.
- destruct H as (vs & Args & Lookup & Nonzero).
rewrite (evaluate_eqn _ _) at 1. cbn [evaluate_body]. rewrite Args, Lookup.
rewrite (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
rewrite H0. rewrite (proj2 (bool_decide_spec _) H1), (proj2 (bool_decide_spec _) H2).
rewrite Timeout. reflexivity.
Qed.

Theorem reached_timeout_propagates {F} root (start : state 64 F) p (s : state 64 F) :
reached root start p s ->
forall t, evaluate (p,s) = (Some panSem.TimeOut,t) ->
fst (evaluate (root,start)) = Some panSem.TimeOut.
Proof.
intros Path; induction Path; intros t Timeout; [exact (f_equal fst Timeout)|].
pose proof (@child_timeout_propagates F p s q u t H Timeout) as ParentTimeout.
destruct (evaluate (p,s)) as [r z] eqn:Parent; cbn in ParentTimeout.
subst r. eapply IHPath. reflexivity.
Qed.

Lemma source_outcome_result_not_timeout r out :
source_outcome r out -> r <> Some panSem.TimeOut.
Proof.
unfold source_outcome. destruct r as [[| | | | value | tag value | event] |];
simpl; intros Outcome Timeout; try contradiction; discriminate Timeout.
Qed.
End Qz35bf.

Module Qz35c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz21d1 Qz2083 Qz21c9 Qzd Qzb Qz202 Qz274 Qz206 Qz207 Qz203 Qz13d6 Qzf58 Qz70 Qz1e Qz2c4 Qz2df Qz2ef Qzeb Qz8a Qz26ce Qz1d0 Qza0 Qzf Qz6f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1f71 Qz476 Qz13e3 Qz11ad Qz357 Qz2ea5 Qz953 Qz47c Qz47d Qz202 Qza1 Qz2861.


Import Qz9e8 Qz35bf.

Import Qz26d0 Qz1c43 Qz47f Qz200 Qz203 Qzc4 Qz274 Qz33c8 Qzf58 Qz280.
Lemma returning_dispatch_edge {F}(head x b last:state 64 F) pc rv lower (Live:state 64 F->Prop):
let a:=frame_call_state(before_selection(dec_clock x))pc in
let z:=leave_dispatch(dec_clock x)b pc in
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Qzf58.driver_prefix head x ->live_history Live head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,z) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
(forall j,~cleanup_step(dec_clock x)z j) ->
history_dispatch_edge Live head a b lower.
Proof.
intros a z Driver Limit Past History On Step Call Pc NC.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,leave_dispatch.
do 3(rewrite leave_go by discriminate).
rewrite(framed_h_sound (strlit "go") frame_dispatch_call eq_refl _ _ _ Call Logic.I).
unfold a;cbn[frame_call_state before_selection set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z frame_guard=eval x frame_guard)by(unfold frame_guard;cbn[eval];now rewrite G).

destruct(frame_loop_enter _ On)as(w & Test & NZ & Cl).
assert(Path:reached driver head frame_loop z).
{ eapply reached_child;[exact(buffer_prefix_reached head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step (or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(frame_loop,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold frame_loop;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(reached_timeout_propagates _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(inner_exit_after_outer _ _ _ _ Next)as Bound.
destruct(evaluate(frame_iteration,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
assert(Again:enters_loop frame_guard z=true).
{ unfold enters_loop;rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite (proj2(N.eqb_neq _ _)Pos);reflexivity. }
assert(High:lower<clock z)by lia.
exists x,pc;exact(conj Past(conj History(conj On(conj Step(conj Again(conj High(conj eq_refl(conj Pc NC)))))))).
Qed.

Lemma returning_dispatch_time {F}(Live:state 64 F->Prop) head a b lower:
history_dispatch_edge Live head a b lower ->lower+1<=clock b.
Proof.
intros(x & pc & _ & _ & _ & _ & _ & High & _);change(lower<clock b)in High;lia.
Qed.
End Qz35c0.

Module Qz35c1.
Import Qz35c0 Qz31d0 Qz33c8.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_sites (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(has_word b(strlit "go")(n2w 0) /\Done b) \/G b) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~(priced_stack_at a op /\driver_stack_placed a) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
history_dispatch_edge G s a b lower ->payment_origin G s a lower ->G a ->G b).

Theorem ordinary_cache_return(s t:S)rv:
mapped s ->G s ->(~settled_root_entry s ->~matched_empty_root s ->ordinary_cache_sites s) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish & Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,state_frame y=state_frame x ->Done x ->Done y)
by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(history_continuing_invariant G (fun x=>Done x) s t rv lower Lf Gf Init (proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j (pre & Prefix & History & On0 & ->) At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(frame_loop_enter _ On0)as(w & _ & _ & Pos);lia. }
destruct(history_iteration_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done0 & Frame & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
- assert(Origin:payment_origin G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin (Lf _ _ Frame Before))as[(Stop & Z)|Next].
+ split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Origin:payment_origin G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above (conj eq_refl History))))).
pose proof(returning_dispatch_edge s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(priced_stack_at a op /\driver_stack_placed a))as[(Test & ev & rec & Fr & Low & Gap & St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(priced_dispatch_footprint a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 Ma) eq_refl _ _ Body) Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End Qz35c1.

Module Qz35c2.
Import Qz1e76.
Import Qz2ec6 Qz21cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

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


Import Qz3595 Qz15a1 Qz2dbf.
Import Qzd77 Qzd Qz190f Qz174c Qz17d2 Qz1935 Qz483 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz3318 Qz3315 Qz1a95 Qz18bb Qzf Qz819 Qz1a0 Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import Qz1a94 Qz193b Qz1a70 Qz1934 Qz432 Qz1a82 Qz1ef6 Qz3591.

Import Qz3599 Qz25e9 Qz3596 Qz30e8 Qz1cd1.
Theorem restore_ordinary_cache_clear (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear t bs arr tx log /\
(forall w q,live_cache s w q ->live_cache t w q) /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit (world & item & Gaps & Place & Cache & Sep & Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log /\ (forall w q,live_cache s w q ->live_cache t w q) /\
creation_cache t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C & W & Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w & next & owns & bytes & _ & _ & _ & _ & _ & Loc & Curr & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_state_restore,s)
(proj1 M) eq_refl _ _ Run)as Ws.
pose proof Cache as(hp & Ptr & A & Cap & Low & Ready).
pose proof Curr as(_top & _ & _ & _ & _ & Key & _).
pose proof Ready as(Key0 & (_ & Slot) & _ & Room & _).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(restore_exit s t _ Run)as(last & W & _ & ->).
destruct(payment_restore_iterations s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds (rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live) W)
as(_ & _ & _ & Reserve & Pass).
assert(Same:item=next).
{ apply(descriptor_same s (empty_locals last) w item next Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold creation_journal_bounds in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
rewrite(warm_heap_unique s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell (empty_locals last) b i=gas_cell s b i).
{ intros b i L U;unfold gas_cell.
refine(proj2(Pass w (w2n bs-w2n w) (fun _=>False) _ _ _
(Qz3315.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
msg fence first prior w (w2n bs-w2n w) Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(warm_heap_unique s ht hp Ph Ptr);lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(replay_separation_end s last bs pl rows n bo arr tx log buf address msg fence first _ b len
(rollback_live_p_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Live)
Tables (or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late) Pass count i h row0 J I Slot0 Hp
(reusable_ready_frame (empty_locals last) last h row0 eq_refl Ready0) Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last (empty_locals last) bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.

Theorem restore_ordinary_cache (start s t:S) bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior ->
pointer_floor (w2n tx) prior ->cache_journal_clear s bs arr tx log ->
evaluate(function_body guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.
End Qz35c2.

Module Qz35c3.
Import Qz35c0 Qz31d0 Qz33c8.
Import Qz359b Qz30e2.
Import Qz30f.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_branches (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x body ls rt v z,reached Qz47d.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->Qz1d0.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->G z) /\
(forall ep,evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select a child_arm ep ->
evaluate(child_arm,ep)=(None,b) ->G ep ->G b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~(priced_stack_at a op /\driver_stack_placed a) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
history_dispatch_edge G s a b lower ->payment_origin G s a lower ->G a ->G b).

Lemma ordinary_cache_split (s:S):
mapped s ->ordinary_cache_branches s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M (Branches & Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore & Child).
destruct(finish_branches_root a b D E)as(ep & _ & Epi & Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_ & Run)|(_ & _ & Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(epilogue_restore_at_entry a ep G lower (proj1 Ma)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)
Restore Epi Time Ga)as Ge.
destruct Exit as[(_ & Run)|(Kind & Path & Arm)].
- left;split;[exact(root_finish_clears_go ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b (mapped_preserved _ _ _ _ Epi Ma) Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.
End Qz35c3.

Module Qz35c4.
Import Qz359b Qz30e2.
Import Qz30f.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz190f Qzd7d Qz174c Qz17d2 Qz1935 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz2b8d Qz3316 Qz32f6 Qz32f7 Qz3212 Qz1a95 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.
Import Qz35c2 Qz3599 Qz35c3 Qz3318.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition replay_data (call:S):=
caller_table_links call /\history_read_limit call dir (w2n tx) /\cache_journal_clear call bs arr tx log /\
exists address,floored_live call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx).

Theorem ordinary_replay_call (call z:S) v:
mapped call ->
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(function_body guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
G call ->
(FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->
G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call (empty_locals call) eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links & Limit & Clear & address & Live).
destruct Gc as(R & Cold & Cache).
split.
+ pose proof(frozen_replay_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live (proj2 R) Limit)as Separate0.
destruct(restore_exit call z _ Ev)as(last & W & _ & ->).
destruct(history_replays_from_separation bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call (empty_locals last) (fun b len K=>Base b len(or_introl K)) Separate0 call last eq_refl eq_refl W)
as(addr & prior & Seed & Steps).
apply(registered_message_frame last (empty_locals last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(history_journal_packets bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+ destruct Live as(prior & Live & Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.
End Qz35c4.

Module Qz35c5.
Import Qz18b3.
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
Import Qz247f Qz1a94 Qz12c Qz190f Qz174a Qz96 Qz136 Qzd8d Qz1a68 Qzf Qza12 Qz1a0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).


Import Qz1d8a Qz331b Qz35c4 Qz1a8b Qz3599 Qz30e8 Qz1cd5 Qz21cc Qz1a95 Qz1935 Qzd77 Qz18b7 Qz1e Qz30f Qzd81 Qzdfe.

Lemma replay_operand (x y:T) bs pl rows n bo arr tx log buf dir msg fence first floor:
mapped x ->creation_journal_bounds bs tx log bo arr floor ->
caller_table_links x ->creation_cache x bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear x bs arr tx log ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first x ->
operand_heap x y ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first y.
Proof.
intros M Bounds Links (world & item & _ & Place & Cache & _ & Tables) Clear Start Op.
destruct(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first x y floor M Bounds Start Op)as(Limit & End).
destruct Op as(G & D & B & W).
destruct Bounds as(Before & After & Bo & Arr & _).
destruct Start as(_ & address & prior & Prev & Fit).
pose proof(rollback_live_p_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first prior Prev)as Live.
pose proof Live as(rn & _ & _ & N & Cap & _ & _ & (h & _ & _ & _ & H & Al & Max & _ & TL & MF & Fst & Limit0 & _) & _).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply W;change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(payment_runtime_frame x y bs tx msg fence first _ h h Tables _ Links).
constructor;[exact H|unfold heap_ptr_at;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- refine(conj Limit(conj _ End)).
assert(New:live_cache y world item).
{ destruct Cache as(top & P & A & Top & Low & C).
exists top;refine(conj _ (conj A(conj Top(conj Low _)))).
- unfold heap_ptr_at;now rewrite G.
- refine(cache_regions_frame x y top top world item C (N.le_refl _) _ D B _);[now rewrite G|].
intros b len a R (_ & Hi);apply W.
pose proof(proj2(proj2(cache_regions_fit x top world item Low C b len R))).
change(w2n top<=scratchStart)in Top;lia. }
intros w row Cy _ b len Seg Up Late.
destruct(live_cache_unique y world item w row New Cy)as(-> & ->).
pose proof(Clear world item Cache Place b len Seg Up Late)as Sep.
intros count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as <-.
unfold heap_ptr_at in Hp;rewrite G,H in Hp;injection Hp as <-.
rewrite(journal_cell_keep x y log tx h i 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame y x h h _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl (eq_sym D)(eq_sym B)).
intros c k a Region(Lo & Hi);symmetry;apply Keep;pose proof(ready_segments_below y h r c k Ready Region);lia.
+ intros(off & Io & S);apply NotTx;exists off;split;[exact Io|].
unfold gas_cell in S|-*;rewrite Keep;[exact S|].
rewrite frame_slot_offset by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End Qz35c5.

Module Qz35c6.
Import Qz12c.
Import Qz359b Qz30e2.
Import Qz30f.
Import Qzb Qzf.
Import Qz200 Qz206 Qz1d0 Qz2ef.
Import Qz361.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz190f Qzd7d Qz174c Qz17d2 Qz1935 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz2b8d Qz3316 Qz32f6 Qz32f7 Qz3212 Qz1a95 Qz18bb Qz18c0 Qzf Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.
Import Qz35c2 Qz3599 Qz35c3 Qz3318.

Import Qz1e76 Qz1f5c Qz2b8d Qz1a0 Qz30e8 Qz1cd5 Qz1a94 Qz3306 Qz359a Qz3596 Qz3595 Qz331b Qz18b7.
Import ListNotations.
Lemma cache_clear_same (x y:S) bs arr tx log:
state_frame y=state_frame x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:cache_placed x w bs).
{ change(cache_placed(state_frame x)w bs);rewrite <-E;exact Place. }
pose proof(live_cache_same y x w row Live (f_equal (fun s=>(memory s,globals s)) (eq_sym E))
(f_equal (@memaddrs 64 _) (eq_sym E))(f_equal (@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal (@globals 64 _) E).
assert(M:memory y=memory x)by exact(f_equal (@memory 64 _) E).
unfold gas_cell in Slot,NotTx;unfold heap_ptr_at in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp
(reusable_ready_frame y x hp r (eq_sym E) Ready) NotTx).
Qed.

Lemma epilogue_cache_clear (start a ep:S) bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:
mapped a ->caller_table_links a ->creation_journal_bounds bs tx log bo arr floor ->
storage_head bs pl rows n bo arr tx log buf msg fence first a frames ->
history_read_limit a dir (w2n tx) ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
evaluate(Qz47d.epilogue_call,a)=(None,ep) ->
cache_journal_clear ep bs arr tx log /\(forall w q,live_cache a w q ->live_cache ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(epilogue_restore_at_entry a ep (fun x=>cache_journal_clear x bs arr tx log /\
forall w q,live_cache a w q ->live_cache x w q) 0 (proj1 M) _ _ Epi (N.le_0_l _)
(conj(proj1(storage_replay_input a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E (C & Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(live_cache_same x y w q (Keep w q L) (f_equal (fun s=>(memory s,globals s)) E)
(f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same (Clear & Keep).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Lookup)as ->.
destruct(ordinary_replay_at_entry a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)
as(Links & _ & _ & address & prior & Live & Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Mx Links Bounds Live Floor Clear Ev (process_exit_frame start a call bs arr tx msg fence first packet Same Exit)
(creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C & Transfer & _).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.
End Qz35c6.

Module Qz35c7.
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
Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz3302 Qz3341 Qz3313 Qz432 Qz13fc Qz258 Qz1a82.

Import Qz2206 Qzf1f Qz1a96 Qz136 Qz477 Qz12c Qz3342 Qz331b Qz1d0 ProtectedGlobal Qzb Qz257 Qz13fa.
Import Qz9b Qz96.
Lemma failed_creation_covered {F}(en sn mid:state 64 F) child
bs pl rows n bo arr tx log buf dir msg fence first floor (owns:word 64->N->Prop):
mapped en ->creation_journal_bounds bs tx log bo arr floor ->
caller_table_links en ->child_message_links en child msg ->frame_record child ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->has_word sn(strlit "child")child ->
gas_cell sn child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid child 160<>panSem.Word(n2w 0) /\
covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg.
Proof.
intros M Bounds Links Child Fr (_ & addr & prior & State & Floor) Sizes Read Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
destruct(failed_replay_path sn mid child Ms K C NZ Run)as(e & last & Fe & W & Fl).
pose proof(eq_trans Fe Eq)as Frame.
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Frame).
pose proof(caller_table_links_frame en e Frame Links)as Le.
pose proof(rollback_live_p_frame en e bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first prior Frame State)as Live.
pose proof(rollback_live_p_live e bs pl rows n bo arr tx first log(n2w 0) addr (BuilderKeyBuffer buf) msg fence first prior Live)as Old.
destruct(payment_restore_iterations e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_ & _ & Protected & _ & Pass).
split.
{ unfold gas_cell;rewrite(f_equal (@memory _ _)Fl:memory mid=memory last).
rewrite(proj1 Protected).
- rewrite(f_equal (@memory _ _)Fe:memory e=memory sn);exact NZ.
- change(w2n heap_limit)with scratchStart;destruct Fr as(L & Top & _).
rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
split.
2:{ exact(child_message_links_frame last mid child msg (f_equal memory Fl)
(journal_message_links e last bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first child
Old Protected Pass Fr (child_message_links_frame en e child msg (f_equal memory Frame) Child))). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _ & Tx & Fence & Msg & Fit & _) & _).
refine(covered_band dir tx _ owns sn mid Ms (covered_same _ _ _ _ en sn Eq Read) _ Dom Byte _ _ _).
- intros h Ptr.
assert(He:heap_ptr_at e h)by(change(heap_ptr_at(state_frame e)h);now rewrite Fe).
unfold heap_ptr_at in He,H;rewrite H in He;injection He as <-.
destruct(proj2(proj2(proj2 Protected)) (w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;split;[change(heap_ptr_at(state_frame mid)top);now rewrite Fl|exact G].
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Run);vm_compute;reflexivity.
- intros b len O _ End p Cell;destruct(Sizes b len O)as(L & Size).
assert(Below:forall q,heap_ptr_at e q ->w2n b+len<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior b len
Live Floor Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End Qz35c7.

Module Qz35c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.


Import Qz257 Qz1cd1.
Theorem caught_deposit_heap {F}(en z:state 64 F) child hp err:
mapped en ->active_child en child ->frame_record child ->
heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
table_heap_frame en z hp hp /\
FLOOKUP(globals z)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals z)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Active Fr Ptr Al Max Run.
set(P:=fun x:state 64 F=>table_heap_frame en x hp hp /\
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts")).
assert(Init:P en).
{ split;[constructor;auto;lia|auto]. }
assert(Heap:forall x,P x ->exists p,heap_ptr_at x p /\aligned 3 p /\w2n p<=w2n heap_limit).
{ intros x (Frame & _);destruct Frame;exists hp;auto. }
assert(Transfer:forall x y p,mapped x ->table_heap_frame x y p p ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y).
{ intros x y p Mx [X Y Ay By B T D E Keep] A I ([U V _ _ B0 T0 D0 E0 Prior] & A0 & I0).
assert(Eq:p=hp)by(unfold heap_ptr_at in X,V;rewrite X in V;now injection V).
subst p;split;[|exact(conj(eq_trans A A0)(eq_trans I I0))].
constructor;try assumption;try congruence.
intros a End;rewrite Keep,Prior by assumption;reflexivity. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq D E Px.
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as Gl.
pose proof Px as([_ Top _ _ _ _ _ _ _] & _).
apply(Transfer x y hp Mx);[constructor;[exact Top|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact E|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Px]. }
destruct(caught_deposit_prefix P child Fr Move Heap Transfer en z err M (conj Init Active) Run)as(Frame & A & I).
exact(conj Frame(conj A(conj I(run_keeps_key _ _ (proj1 ws_pointer_after_init)
(function_body guestFn_create_finish,en)(proj1 M)eq_refl _ _ Run)))).
Qed.
End Qz35c8.

Module Qz35c9.
Import Qz1a0 Qz3595 Qz196e Qz96 Qz45e.
Import Qz9b Qz136 Qz6f Qzeb.
Import Qzf11 Qzf1f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz47c Qz12dc Qz1972 Qz17d0 Qz33d Qz206 Qz2d0 Qz136 Qzd9f Qz377 Qz483 Qz487 Qz1e Qzef6 Qzee9 Qz2ef Qz1928 Qz30f Qz1d0 Qza14 Qz489 Qza0 Qza1 Qz320e Qz2ea6 Qz18bb Qz1e3 Qzf Qz196f Qz1252 Qz255 Qz18b3.
Import Qz1975 Qz1248 Qz1029 Qz1c45 Qz1ebb Qz28a7.
Import Qz2ea2 Qz2ea3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz320f Qz2ea1 Qz1b56 Qz15.
Import Qzd Qzb Qz1720 Qz2046 Qz3210 Qz203b Qz3211 Qz1977 Qz95a Qz197b.
Import extra.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Import Qz257 Qzdfe Qz196e.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep (x y:S) hp:
mapped x ->heap_ptr_at x hp ->memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
scratch_frame x y ->step x y.
Proof.
intros M H Dom Byte Ws (Keys & Words) (Re & Cold & Cache).
pose proof(proj1 Re)as(top & os & fs & warm & Ptr & Al & Max & _).
assert(Eq:hp=top)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.

Lemma ordinary_scratch_step (p:prog 64)(x y en:S) o:
mapped en ->reached Qz33d.finish_body en p x ->
scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & _).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,x) (proj1 Mx)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) Qz33d.finish_body en p x (proj1 M) eq_refl At)) _ _ E).
Qed.

Definition ordinary_finish_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>step call z
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem ordinary_finish_effects(en z:S) r:
mapped en ->empty_word en ->
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) ->
ordinary_finish_writers en ->
evaluate(Qz33d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry (kid & rec & parent & Active & Cur & Par & Fk & Fp) Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qz33d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qz1248.preserves_lexical_phrase Qz33d.finish_body en P Qz33d.finish_body).
{ refine(lexical_finish_effects Qz33d.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals HostMemory.HostMemory) E)|exact(f_equal (@memaddrs 64 HostMemory.HostMemory) E)|exact(f_equal (@be 64 HostMemory.HostMemory) E)].
- intros k e K x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(lreach_reached _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
split.
2:{ destruct(finish_frame_lexical en x _ kid rec parent(proj1 M) Active Cur Par Fk Fp Lex)as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;unfold finish_layout;rewrite Kind;exact(finish_frame_lexical en x site kid rec parent(proj1 M) Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(classify_exception f Kind)in Here;exact(finish_exception_unreached en x site args Lex Here).
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body (set_locals ls(dec_clock x)) y en o M Inside
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (lr0 _ _)(Intro en M Init) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.
End Qz35c9.

Module Qz35ca.
Import Qz1a8b Qz18b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import Qz35c8 Qz2ea1 Qz35c9 Qz359e Qz35a4 Qz257 Qz1cd1.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Definition ordinary_publications (entry:S):=forall x fin hp len v,
reached (function_body guestFn_create_finish) entry(function_body guestFn_set_code)x ->
payment_code_target bs tx msg fence first x ->
has_word x(strlit "code")hp ->has_word x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
caller_table_links x ->G x ->G fin.

Theorem ordinary_deposit (entry last:S) child r:
mapped entry ->owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
active_child entry child ->frame_record child ->
(forall v,r=Some(panSem.Return v) ->payment_deposit_targets entry bs tx msg fence first child /\caller_table_links entry /\ordinary_publications entry) ->
evaluate(function_body guestFn_create_finish,entry)=(r,last) ->
finish_or_error r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time (Reg & Cold & Cache).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Cap & _).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm & key & Ch & Ms & Cell & Above & Held) & Links & Publish).
destruct(normal_install_prefix entry last child pm ret M Active Ch Ms Run)
as(len & c & done_ & Visit & Narg & Small & _ & Msg & _ & Fee & Install & Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:heap_ptr_at c hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x & y & rv & Site & Code & Len & Limit & Fr & Gl & Body & Close & (m & addr & LocalMsg & Addr & Read) & High).
unfold has_word in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as <-.
pose proof(fee_then_install entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(install_high entry c x child _ Fee Gl High)as(_ & Keep).
unfold gas_cell in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_ & Roof & _);rewrite(frame_slot_offset child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:payment_code_target bs tx msg fence first x).
{ destruct(payment_reserved_query entry bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(payment_runtime_frame entry x bs tx msg fence first owns _ _ (proj1 Reg) Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(evaluate_invariants _ _ _ _ Install)as(Di & _ & Bi & _).
assert(Eq:memory_globals last=memory_globals y)by(rewrite <-Back;exact(f_equal (@memory_globals _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top & _ & _ & _ & Top & _).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M Hit)) Top _ _ _ _ Py).
+ rewrite D,<-(f_equal (@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qze0d.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qz35ca.

Module Qz35cb.
Import Qz6f Qzeb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f5c Qz26ad Qz2606 Qz1866 Qz96 Qz19c8 Qz130e Qza0 Qzf0f Qz1569 Qzf Qz819 Qza12 Qz166b Qz19c5 Qz1a0 Qz145a Qzc46.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1cd5 Qz1f0b Qz1cdf Qz30f0 Qzd81 Qzf20.

Import Qz20f7 Qz257 Qz258 Qzb Qz345 ProtectedGlobal Qz1570 Qz1e Qz12c Qz1210 Qz45e.
Import pan_commonProps.


Import Qz3591 Qz1574 Qz1575.
Import list.


Import Qz3592 Qz3594 Qzdff Qz1d0 Qza0 Qz2ef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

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


Import Qz3595 Qz15a1 Qz2dbf.
Import Qzd77 Qzd Qz190f Qz174c Qz17d2 Qz1935 Qz483 Qz1e Qz2ef Qz95a Qz30f Qz1d0 Qz3318 Qz3315 Qz1a95 Qz18bb Qzf Qz819 Qz1a0 Qz1e2 Qzf53 Qz18b3.
Open Scope N_scope.

Import alignment.

Import Qz1a94 Qz193b Qz1a70 Qz1934 Qz432 Qz1a82 Qz1ef6 Qz3591.

Import Qz3599 Qz25e9 Qz3596 Qz30e8 Qz1cd1.
Import Qz1c49 Qzf11 Qzf1f Qz21cc Qzd80.

Theorem ordinary_access_cache (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s h child ac sk ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run (world & item & Gaps & Place & Cache & Sep & Tables)
(w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Loc & Live & Gap & Apart & Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=cache_ownership w q bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)s)as(k & Eff).
destruct(owned_access_rollback s t bs tx msg fence first X child h ac sk rv k
M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_ & New & Keep & _).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(join_reservations s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(owned_access_rollback s t bs tx msg fence first Both child h ac sk rv k
M Ch Fr Access Links All (or_introl Bs)(or_introl Tx)(or_introl Msg) Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cache as(hp & Ptr & Al & Max & Low & Ready).
assert(Current:live_cache t w q).
{ exists hp;split;[unfold heap_ptr_at;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(cache_regions_frame s t hp hp w q Ready (N.le_refl _) (Keys _) Dom Byte _)))).
intros b len a C A;exact(Keep b len a (or_intror C) A). }
assert(Placed:cache_placed t w bs).
{ destruct Place as(lo & hi & Minimum & Forest).
exists lo,hi;split;[exact Minimum|].
apply(cache_bounded_writes s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep (n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj (or_intror Region)(conj MsgGap(conj (or_intror Owned)
(conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe & O);exact(conj Safe(or_intror O)).
Qed.
End Qz35cb.

Module Qz35cc.
Import Qzb Qz136 Qzf11 Qzf1f Qz9b.
Import Qz3302 Qz3331 Qzd6c.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz84d Qz12c Qzd Qz258 Qz96 Qz1210 Qz1e Qz1c49 Qzeb Qzf0f Qz2046 Qz18bb Qz1723 Qzf Qz819 Qza12 Qz6f Qz848 Qz1a0 Qz118b Qzd7b Qz89e Qze6a Qze32 Qz18b3.
Open Scope N_scope.

Import Qz316d.
Import SourceSemantics Parameters.
Local Opaque evaluate guest_table.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem ordinary_rollback_catalog z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
has_word call(strlit "child")ch ->frame_record ch ->
child_access_rows call h ch ac sk ->child_message_links call ch msg ->
covered_reads dir lo ceiling owns call ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call ->reg z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links (p & parts & records & zones & ix & Ptr & Frozen & Span) Run (Tables & Catalog).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)call)as(k & Work).
destruct(owned_access_rollback call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_ & Post & Keep & _ & hp & old & fresh & Layout & Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ call z _ (proj1 M) Run);vm_compute;reflexivity. }
split;[exact Post|].
pose proof(proj1 Layout)as HP;unfold heap_ptr_at in Ptr,HP;rewrite HP in Ptr;injection Ptr as <-.
refine(frozen_cold_catalog call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh [ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Frozen _).
- unfold heap_ptr_at;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End Qz35cc.

Module Qz35cd.
Import Qz1a0 Qz3595 Qz196e Qz96 Qz45e.
Import Qz9b Qz136 Qz6f Qzeb.
Import Qzf11 Qzf1f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz47c Qz12dc Qz1972 Qz17d0 Qz33d Qz206 Qz2d0 Qz136 Qzd9f Qz377 Qz483 Qz487 Qz1e Qzef6 Qzee9 Qz2ef Qz1928 Qz30f Qz1d0 Qza14 Qz489 Qza0 Qza1 Qz320e Qz2ea6 Qz18bb Qz1e3 Qzf Qz196f Qz1252 Qz255 Qz18b3.
Import Qz1975 Qz1248 Qz1029 Qz1c45 Qz1ebb Qz28a7.
Import Qz2ea2 Qz2ea3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz320f Qz2ea1 Qz1b56 Qz15.
Import Qzd Qzb Qz1720 Qz2046 Qz3210 Qz203b Qz3211 Qz1977 Qz95a Qz197b.
Import extra.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Import Qz257 Qzdfe Qz196e.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import Qzd Qz972 Qzb Qz12dc Qz2d0 Qz136 Qz1209 Qz120a Qzc4 Qzd9f Qz483 Qz1e Qz1226 Qzee9 Qzeb Qz95a Qz1d6 Qz1d0 Qz316d Qz1a8a Qz203b Qz18bb Qz1980 Qz1208 Qz1723 Qzdff Qzf Qz819 Qz13c1 Qz6f Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Import Qz35c9.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case (call:S):=exists len cap,has_word call(strlit "n")len /\
eval call(gas_load(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0 /\w2n len<=w2n cap.

Lemma ordinary_retdata (x z:S) args body ls rt r ev:
mapped x ->active_child x ev ->frame_record ev ->empty_word x ->
Qz1d0.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow (Reg & Cold & Cache).
destruct Ew as(empty & Empty).
pose proof(proj1 Reg)as(hp & os & fs & warm & Layout).
change(owned_rollback_layout call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & Gr & _).
pose proof(ep_entry_body x _ args body ls rt (proj1 M) Enter)as B.
assert(Decl:ep_bodyof(strlit "set_retdata")=function_body guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qz13c1.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
destruct(shaped_one val Shape)as(len & ->).
destruct(quiet_call_finishes_as_return x z (strlit "set_retdata") args (function_body guestFn_set_retdata) ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Arg:has_word call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(scratch_frame_slot_disjoint ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(decide(len=n2w 0))as[->|Nonzero].
+ destruct(clear_return_footprint call z ev empty rv Arg Ev Empty Run)as(Gl & W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room call z hp M Ptr Dom Byte _ _ (conj Reg(conj Cold Cache))).
* now rewrite Gl.
* split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+ destruct(active_frame_read call ev 216 M Fr Ev ltac:(lia) eq_refl)as(cap & Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _ (ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(Qz142c.retdata_arguments x _ _ ls rt (proj1 M) Enter)as(src & size & Args & _ & N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(returned_retdata_body_length call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct(fresh_retdata_body call z ev hp len cap rv (proj1 M) Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia) Arg Cap Grow Small Run)
as(Keys & Bounds & Destination & Used & Capacity & W).
set(top:=grown_retdata_heap hp len)in *.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Keys,FLOOKUP_UPDATE|
unfold top,grown_retdata_heap,heap_next;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
* refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
* refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.
End Qz35cd.

Module Qz35ce.
Import Qz1a0 Qz3595 Qz196e Qz96 Qz45e.
Import Qz9b Qz136 Qz6f Qzeb.
Import Qzf11 Qzf1f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz47c Qz12dc Qz1972 Qz17d0 Qz33d Qz206 Qz2d0 Qz136 Qzd9f Qz377 Qz483 Qz487 Qz1e Qzef6 Qzee9 Qz2ef Qz1928 Qz30f Qz1d0 Qza14 Qz489 Qza0 Qza1 Qz320e Qz2ea6 Qz18bb Qz1e3 Qzf Qz196f Qz1252 Qz255 Qz18b3.
Import Qz1975 Qz1248 Qz1029 Qz1c45 Qz1ebb Qz28a7.
Import Qz2ea2 Qz2ea3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qz320f Qz2ea1 Qz1b56 Qz15.
Import Qzd Qzb Qz1720 Qz2046 Qz3210 Qz203b Qz3211 Qz1977 Qz95a Qz197b.
Import extra.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Import Qz257 Qzdfe Qz196e.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35be.
Import Qz47d Qz1a9a Qz1989 Qz474 Qz47c Qz47e Qz35c1 Qz34d Qz2db5.
Import Qz35c9 Qz35cd.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other (f:funname) (args:list(exp 64)) (call z:S) :=
if bool_decide(f=strlit "set_retdata") then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->step call z
else if bool_decide(f=strlit "incorporate_child_on_success") then
forall parent,active_child call parent ->frame_record parent ->~empty_merge_input call parent ->step call z
else step call z.

Definition ordinary_heavy_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
match classify_finish f with
|finish_other=>ordinary_other f args call z
|finish_stack|finish_copy=>G call ->finish_layout x f args
|_=>True end.

Theorem ordinary_writers_from_heavy (en:S):
mapped en ->empty_word en ->
(exists kid rec parent,active_child en kid /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent /\frame_record kid /\frame_record parent) ->
ordinary_heavy_writers en ->
ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty (kid & rec & parent & HeadActive & Cur & Par & Fk & Fp) Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(classify_finish f);try exact Site.
pose proof(lreach_reached _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(finish_frame_lexical en x site kid rec parent(proj1 M) HeadActive Cur Par Fk Fp Lex)as(ev & Active & Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room x z args body ls rt r ev Mx Active Placed (reached_global_word _ _ _ _ _ At Empty) Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+ apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside (matched_access_frame call z child rv Mx Ch Ac St Body) Body).
* exact(Site Different).
+ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") args body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
destruct(classic(empty_merge_input call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside (proj1(empty_registered_merge call z ev rv Mx Active Placed Zero Body)) Body).
Qed.
End Driver.
End Qz35ce.

Module Qz35cf.
Import Qz3302.
Import Qz18b7 Qz18b3.
Import Qzfec.
Import Qz35ca Qz2ea2.
Import Qzf53 Qz17d2 Qz1e2.
Import Qz35c4 Qz190f Qzd77 Qzd80 Qzd7d.
Import Qz35cb Qz35cc Qz3330 Qzf1f Qz19b9 Qz2b8d Qz12dc.
Import Qz1f71 Qzf58 Qz207 Qza1.
Import Qzeec Qz30f Qz487 Qzee9 Qz1977 Qz95a.
Import Qz1972 Qz17d0 Qz1c45 Qz1ebb Qz1029 Qz203b Qz3211 Qz320f Qz1b56 Qz2046 Qz3210 Qz1720 Qz197b.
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
Import Qzd80 Qz18b7 Qz1a82 Qz231f Qzd77 Qz12c Qz47c Qz47d Qzb Qz190f Qz477 Qz33d Qz474 Qz18e Qz206 Qz207 Qz36a Qz483 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3313 Qz331f Qz3302 Qz3323 Qz2ea6 Qz3212 Qz2ea3 Qz3217 Qz2ea5 Qz308b Qz31a3 Qz30e2 Qz18bb Qz1e3 Qzf Qz819 Qz18b3.
Import Qz3324 Qz3325 Qz15 Qz45e Qzd7d.
Import Qz3327.
Import Qz3322 Qz2ec7 Qz1ba7 Qz1b21 Qz136.
Import Qz2ea1 Qz247e Qza14 Qz1a70 Qzf20 Qz9b Qzdfe Qzd9f Qzd.
Import Qz332d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz332e Qz332f Qz2068 Qz2035 Qz2038 Qz1c6b Qz1973 Qz28a7 Qzf63 Qz3018 Qz788 Qz7ca Qz9b Qz26 Qzef0.
Local Opaque guestAst.
Import Qz35ce Qz35cd Qz359e Qz1227.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with (pub:S->Prop)(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qz33d.finish_body en site x ->calls_here site f args ->
Qz1d0.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
classify_finish f=finish_other ->f<>strlit "set_retdata" ->
if bool_decide(f=strlit "rollback_child_access") then
(~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->
G call ->covered_reads dir (w2n arr+128) (w2n tx) owns call /\
(forall kid,active_child en kid ->child_message_links call kid msg)
else if bool_decide(f=strlit "incorporate_child_on_success") then
forall ev,active_child call ev ->frame_record ev ->~empty_merge_input call ev ->G call ->
G z
else if bool_decide(f=strlit "state_restore") then
G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first call
else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) ->
(forall kid rec,active_child en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
payment_creation_record en bs tx msg fence first kid rec) /\
caller_table_links en /\pub call.

Definition ordinary_row_writers :=
ordinary_rows_with (ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Lemma ordinary_rows_resolve (pub:S->Prop) (en:S):
mapped en ->ordinary_rows_with pub en ->
(forall call,reached Qz33d.finish_body en (function_body guestFn_create_finish) call ->pub call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec & Links & Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit (site_child site _ args x _ ls rt Here Enter)).
Qed.

Definition ordinary_parent_layout (fin:S) child rec parent prev:=
finish_entry_facts fin child rec parent prev /\gas_cell fin parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
gas_cell mid parent 216=panSem.Word(n2w 0)).

Lemma ordinary_writers_from_rows fin child rec parent prev:
(forall b k,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
ordinary_parent_layout fin child rec parent prev ->
ordinary_row_writers fin ->
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room (Facts & Zero & Creation) Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(classify_finish f)eqn:Kind;try exact Logic.I.
- pose proof(classify_stack _ Kind)as Name;subst f;intros _;unfold finish_layout;rewrite Kind.
destruct(finish_push_writable_room fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero) H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap) end)
H34 H35 Lex Here)as(Parent & _ & Write).
exists parent;auto.
- pose proof(classify_copy _ Kind)as Name;subst f;intros _;unfold finish_layout;rewrite Kind.
exact(finish_copy_extent x z args body ls rt r (path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex)) Enter Eval End
(saved_finish_copy_above fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(other_light f Allow Kind Other No)as Light.
unfold light_call in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(finish_frame_lexical fin x site child rec parent (proj1 H1) H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z ev r Mx (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record & Links & Publish).
destruct(payment_creation_at_finish fin x site args rec child bs tx msg fence first _ ls rt
(proj1 Mx) H3 H2 (Record child rec H2 H3) Lex Here Enter)as(Child & Key).
change(active_child x child)in Child;unfold active_child in Active,Child.
rewrite Active in Child;injection Child as <-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind & pm & Tag & Field & _).
destruct(payment_creation_caller fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)
as(_ & _ & Frame & _).
exact(caller_table_links_frame fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "state_restore") args body ls rt r
(proj1 Mx) restore_quiet Enter Eval End)as(rv & ->).
assert(B:body=function_body guestFn_state_restore)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z rv Mx Base Bounds Eval Live (Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,has_word call(strlit "child")kid /\snapshot_covers(memory call)kid 168 264 /\snapshot_covers(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit & Links).
destruct(rollback_site_rows fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)
as(Ch & _ & h & ac & sk & Access & _).
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "rollback_child_access") args body ls rt r
(proj1 Mx) ltac:(vm_compute;reflexivity) Enter Eval End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg & Cold & Cache).
split.
- exact(ordinary_rollback_catalog call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (w2n arr+128) (w2n tx) z rv child h ac sk Mx Bs Tx Msg Ch H6 Access (Links child H2) Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv
Mx Ch H6 Access (Links child H2) Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral (len & room & Arg & Read & NZ & Fits).
destruct(finish_frame_lexical fin x site child rec parent (proj1 H1) H2 H3 H4 H6 H7 Lex)as(ev & Active & Placed).
pose proof(nonliteral_capacity fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R)) Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1 (lreach_reached _ _ _ _ Lex))as Mx.
rewrite(Qz1227.retdata_parent_read call ev 216 _ Mx Placed Active ltac:(cbn;auto) Empty)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End Qz35cf.

Module Qz35d0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1eb9 Qz1c6b Qz1eba Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz49c Qz4a4 Qz2d7 Qz4a2 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb Qz2ef Qz1e3 Qz2c0 Qz769 Qz11ad.
Open Scope N_scope.
Import Qz1ebc Qzf11 Qz1720 Qz197a Qzf60 Qz1ae1 Qz496 Qzc7 Qz6f Qzeb Qze32 Qza12 Qze00.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1ebd.
Lemma creation_record_locals {F}(e sn:state 64 F) rec kind pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->gas_cell e rec 40=panSem.Word pm ->
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->
has_word sn(strlit "kind")kind /\has_word sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.

change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as <-.
lazymatch type of Ev2 with eval ?s _=Some ?a =>
assert(T:a=ValWord kind)by(apply(record_value s rec 16 kind a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2]) end.
subst v2.
lazymatch type of Ev3 with eval ?s _=Some ?a =>
assert(T:a=ValWord pm)by(apply(record_value s rec 40 pm a);[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3]) end.
subst v3.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End Qz35d0.

Module Qz35d1.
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
Import Qzd80 Qz18b7 Qz247f Qz2206 Qz2481 Qz2482 Qz247e Qz2774 Qz2775 Qz2480 Qz2483 Qz1a70 Qz1a82 Qzd77 Qz12c Qzd Qzb Qz1a86 Qz190f Qz247d Qz4a9 Qz4a3 Qz477 Qz33d Qz174a Qz96 Qz136 Qz378 Qz36a Qzd9f Qz314 Qz281 Qz1e Qz36b Qz1d0 Qza0 Qza1 Qz333c Qz3322 Qz3323 Qz3339 Qz1a95 Qz2ec7 Qz3097 Qz309b Qz1ba7 Qz169b Qzf Qz352 Qz35c Qz18b3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz3302 Qz3341 Qz3313 Qz432 Qz13fc Qz258 Qz1a82.

Import Qz2206 Qzf1f Qz1a96 Qz136 Qz477 Qz12c Qz3342 Qz331b Qz1d0 ProtectedGlobal Qzb Qz257 Qz13fa.

Import Qz1abe Qzf20 Qz1d8a.
Lemma caught_creation_covered (s sn en z h last t:T) child err empty
bs pl rows n bo arr tx log buf dir msg fence first floor (owns:word 64->N->Prop):
mapped s ->frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
caller_table_links s ->creation_journal_bounds bs tx log bo arr floor ->
child_message_links s child msg ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first s ->
runtime_tables_owning s bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns s ->
state_frame sn=state_frame s ->evaluate(creation_finish_prefix,sn)=(None,t) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
gas_cell t child 160<>panSem.Word(n2w 0) /\
covered_reads dir (w2n arr+128) (w2n tx) owns t /\child_message_links t child msg.
Proof.
intros M Fr Act Empty Links Bounds Child Start Rt Read Eq Whole Pre Run Caught Err Handler End.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
destruct(recovery_held s h child bs tx msg fence first owns Fr Fee Rt)as(Rh & First & Lh & Chh).
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
assert(Op:operand_heap s h).
{ pose proof Fee as(G & D & B & W0);exact(conj G(conj D(conj B(recovery_low _ _ _ Fr Fee)))). }
destruct(history_start_operand bs pl rows n bo arr tx log buf dir msg fence first s h floor M Bounds Start Op)
as(_ & addr & prior & State & Floor).
destruct(handler_replay_path h u Mh Restore)as(e & w & Fe & W & Fl).
assert(Me:mapped e)by(change(mapped(state_frame e));now rewrite Fe).
pose proof(caller_table_links_frame h e Fe (Lh Links))as Le.
pose proof(rollback_live_p_frame h e bs pl rows n bo arr tx first log(n2w 0)addr (BuilderKeyBuffer buf) msg fence first prior Fe State)as Live.
pose proof(rollback_live_p_live e bs pl rows n bo arr tx first log(n2w 0) addr (BuilderKeyBuffer buf) msg fence first prior Live)as Old.
destruct(payment_restore_iterations e w bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_ & _ & Protected & Reserve & Pass).
pose proof(epilogue_trans h e u (epilogue_frame h e Fe)
(epilogue_trans e w u Protected (epilogue_frame w u Fl)))as High.
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
split.
{ rewrite (f_equal(fun st=>gas_cell st child 160)End:gas_cell t child 160=gas_cell last child 160),Flag.
intro Bad;injection Bad as Eq0;exact(NZ Eq0). }
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }


pose proof(owning_state_frame w u bs tx msg fence first owns Fl
(Reserve owns (owning_state_frame h e bs tx msg fence first owns Fe Rh)))as Ru.
destruct(recovery_held u t child bs tx msg fence first owns Fr Change Ru)as(_ & Final & _ & Transfer).
split.
2:{ apply Transfer;exact(child_message_links_frame w u child msg (f_equal memory Fl)
(journal_message_links e w bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first child
Old Protected Pass Fr (child_message_links_frame h e child msg (f_equal memory Fe) (Chh Child)))). }
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Byte & _).
pose proof Live as(_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & Max & _ & Tx & Fence & Msg & Fit & _) & _).
refine(covered_band dir tx _ owns sn t Ms (covered_same _ _ _ _ s sn Eq Read) _ Dom Byte _ _ _).
- intros low Ptr.
assert(He:heap_ptr_at e low).
{ change(heap_ptr_at(state_frame e)low);rewrite Fe;change(heap_ptr_at h low).
unfold heap_ptr_at;rewrite Keys;change(heap_ptr_at(state_frame s)low);now rewrite <-Eq. }
unfold heap_ptr_at in He,H;rewrite H in He;injection He as <-.
destruct(proj2(proj2(proj2 High)) (w2n hp)(ex_intro _ hp(conj (eq_trans (f_equal (fun g=>FLOOKUP g(strlit "heap_ptr")) (f_equal (@globals 64 _) (eq_sym Fe))) H)(conj(N.le_refl _)Max))))as(top & Stop & G & _).
exists top;split;[unfold heap_ptr_at;rewrite(proj1 Change);exact Stop|exact G].
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Whole);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Whole);vm_compute;reflexivity.
- intros b len O _ Bound p Cell.
pose proof Rt as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sizes).
destruct(Sizes b len O)as(L & Size & _).
assert(Below:forall q,heap_ptr_at e q ->w2n b+len<=w2n q).
{ intros q Q;unfold heap_ptr_at in H,Q;rewrite H in Q;injection Q as <-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr (BuilderKeyBuffer buf) msg fence first prior b len
Live Floor Le Bound)as Group.
exact(eq_trans(Final b len O p Cell)(eq_trans(f_equal(fun a=>memory a p)Fl)
(eq_trans(proj2(Pass b len (fun _=>False)L Size Below Group)p Cell)
(eq_trans(f_equal(fun a=>memory a p)Fe)(eq_trans(First b len O p Cell)(f_equal(fun a=>memory a p)(eq_sym Eq))))))).
Qed.
End Qz35d1.

Module Qz35d2.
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
Import Qzd80 Qz21dd Qz2780 Qz2482 Qz276c Qz251e Qz1a70 Qz1a82 Qz23b2 Qz231f Qz1f71 Qzd77 Qz12c Qzd Qzb Qz190f Qz477 Qz33d Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza0 Qza1 Qz333c Qz334b Qz333a Qz3322 Qz2ea1 Qz2ea3 Qz1a8b Qz2ec7 Qz1ba7 Qz1b21 Qzd81 Qz1a68 Qzf Qz819 Qz352 Qz35c Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Import Qza01 Qz3075.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.

Import Qz334d Qz332d.
Lemma normal_creation_clean (en mid last:T) child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
evaluate(Qz33d.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
gas_cell mid child 160=panSem.Word(n2w 0).
Proof.
intros M A Fr (fp & top & Fp & Sp & Le & Top) Links Owned Room Reg Publish Run Time Ret (target & Read & Above0 & Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp & os & fs & ws0 & H & Al & Cap & _).
destruct(returned_setter_credit en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }

destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.

destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_return_time _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Low:scratchStart<=w2n(child+n2w 160)%w).
{ destruct Fr as(L & Roof & _);rewrite frame_slot_offset by lia;lia. }
assert(Order:history_order x (child+n2w 160)%w).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|].
destruct Fr as(L & Roof & _);rewrite frame_slot_offset by lia;lia. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)
(conj Rx(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links))
_ Low Order)as(_ & Keep).
unfold gas_cell;rewrite(f_equal fst MG:memory mid=memory y),Keep;exact Zero.
Qed.
End Qz35d2.

Module Qz35d3.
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
Import Qzd80 Qz21dd Qz2780 Qz2482 Qz276c Qz251e Qz1a70 Qz1a82 Qz23b2 Qz231f Qz1f71 Qzd77 Qz12c Qzd Qzb Qz190f Qz477 Qz33d Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza0 Qza1 Qz333c Qz334b Qz333a Qz3322 Qz2ea1 Qz2ea3 Qz1a8b Qz2ec7 Qz1ba7 Qz1b21 Qzd81 Qz1a68 Qzf Qz819 Qz352 Qz35c Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Import Qza01 Qz3075.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.

Import Qz334d Qz332d.

Import Qz35d0 Qz35d1 Qz35d2 Qz331b Qz3302 Qz1029 Qz2ea2 Qz2481 Qzf1f Qz2068.

Lemma clean_creation_covered (en sn mid last:T) child rec parent prev result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->history_order en child ->
creation_journal_bounds bs tx log bo arr floor ->
caller_table_links en ->child_message_links en child msg ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
evaluate(Qz33d.finish_body,en)=(result,last) ->lower<=clock last ->
lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
gas_cell sn child 160=panSem.Word(n2w 0) ->has_word sn(strlit "child")child ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid child 160<>panSem.Word(n2w 0) ->
covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg.
Proof.
intros Facts (ev & slot & p & Ev & Slot & _ & _ & _ & kind & pm & Tag & Field & Target)
Order Bounds Links Child Seed Owned Room Reg Read Publish Body Cut Lex Eq K Zero Ch Run Fail.
destruct Facts as(_ & _ & _ & empty & _ & _ & _ & _ & _ & M & A & Cur & _ & _ & Fr &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
unfold active_child in Ev;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Slot;injection Slot as <-.
destruct(creation_record_locals en sn rec kind pm Cur Tag Field Lex)as(Kind & Msg).
unfold has_word in Kind;rewrite K in Kind;injection Kind as <-.
destruct(deposit_frames _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) (proj1 M) K Ch Msg Zero Run)
as(d & done & Site & C & N & Same & [(rv & Exec & End)|(err & h & final & Exec & _ & Err & H & Handler & End)]).
- exfalso;apply Fail.
assert(Z:gas_cell en child 160=panSem.Word(n2w 0))by(exact(eq_trans (f_equal(fun a=>gas_cell a child 160)(eq_sym Eq)) Zero)).
refine(normal_creation_clean en mid last child pm result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Body Cut _ (Target eq_refl Z)).
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exact(proj2(caught_creation_covered en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed (proj1 Reg) Read Eq Run (eq_trans Same Eq) Exec H Err Handler End)).
Qed.
End Qz35d3.

Module Qz35d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cd1 Qz1cd5 Qz1f0e Qz20ce Qz20d2 Qz20d1 Qz20e8 Qz12c Qz257 Qz1622 Qz1b30 Qzda6 Qz200 Qz1b53 Qz1b20 Qzd9f Qzfc5 Qz1210 Qz1e Qz13b8 Qzfa Qz2ef Qz1d0 Qza0 Qz1623 Qzf Qz819 Qz15 Qz1a0 Qzaf.
Import Qz2118 Qz1f5c Qz1f6b Qz2e75 Qz30e2 Qz1cdf Qz1f6e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

Import Qz2172 Qz21cc Qz1ba7.

(* A suspended parent may have moved either collection to the heap.
   Cache arrays above the message use the packet gap, earlier arrays
   use the end of their segment. *)
Definition extra_cache_word {F}(s:state 64 F) (bs a:word 64):=
w2n a+8<=w2n bs \/
exists world item b len,live_cache s world item /\cache_regions world item b len /\contained_word b len a.

Lemma packet_avoids_cache {F}(s:state 64 F) bs tx msg fence first frames parent previous ws item hp:
heap_ptr_at s hp ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
live_cache s ws item ->cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
reserved_chain s bs tx msg fence first frames ->List.In(parent,previous)frames ->
reserved_log s bs tx msg fence first parent ->packet_cache_gap msg s frames ->
(forall a,extra_cache_word s bs a ->w2n a+8<=w2n hp) /\
(forall base size,packet_allocations s parent base size ->
forall a,extra_cache_word s bs a ->w2n a+8<=w2n base \/w2n base+size<=w2n a).
Proof.
intros Hp Bs End Live Placed Loc (owns & Reg & Held) In Log Gap.
pose proof(proj2(cache_slot_below_block s ws bs item Live Placed))as Floor.
split.
- intros a [Early|(w & q & b & len & L & R & W)];[lia|].
destruct L as(h & H & _ & _ & Ws & C).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(cache_regions_fit s hp w q Ws C b len R)))as Fit.
unfold contained_word in W;lia.
- intros base size Alloc a A.
assert(Above:w2n msg+176<=w2n base).
{ destruct Alloc as[Seg|(l & cap & Slot & D & K & Sm & Low & _)].
- exact(proj2(Held parent previous In base size Seg)).
- exact(proj1(Log l base cap Slot D K Sm Low)). }
destruct A as[Early|(w & q & b & len & L & R & W)];[lia|].
destruct(live_cache_unique s ws item w q Live L)as[-> ->].
unfold contained_word in W;destruct R as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b len Seg)))as[High|Before];[|lia].
specialize(Gap ws item Live parent previous In base size Alloc b len Seg High).
unfold segment_apart in Gap;lia.
Qed.
End Qz35d4.

Module Qz35d5.
Import Qz11e9.
Import Qz331e Qz1210 Qz1723.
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
Import Qz2e9 Qz1f6b Qz1f69 Qz1f6a Qzd Qzb Qz197b Qz12dc Qz2d7 Qz136 Qz1b20 Qzd9f Qz2056 Qz120e Qz483 Qz1212 Qz1e Qzee9 Qz1af3 Qz95a Qz1af6 Qz30f Qz1d0 Qz3212 Qz18bb Qz1ba7 Qzf Qz1029 Qz1afe Qz1af0 Qz496 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzf0e Qz308c Qz3072.
Import extra.
Import SourceSemantics.

Import Qzd80 Qz18b7 Qz1a70 Qzd77 Qz2d0 Qzef0 Qz2ec8 Qz307e Qz18d2 Qzd81 Qza01 Qz848.
Import Qz35d4 Qz30e2 Qz30e8 Qz1f6e Qz1afd.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.

Lemma ordinary_success_cells(u z:state 64 F) child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->
has_word u(strlit "child")child ->has_word en(strlit "child")child ->
active_child u parent ->empty_word u ->lookup_handles u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
history_parent_packet bs tx msg fence first u parent ->
(forall previous,packet_cache_gap msg u [(parent,previous)]) ->
creation_cache en bs pl rows n bo arr tx log buf msg fence first ->
owned_rollback_layout en bs tx msg fence first hp old fresh warm owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached incorporate_success_call u(function_body guestFn_incorporate_child_on_success)en ->
evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence watch \/extra_cache_word en bs watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles (previous & rest & Pl & Cur & Pk & C & Logs) Clear (world & item & Loc & Placed & Live & _) Rows Cover Visit Run.
assert(Stack:startup_stack u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:indexed_stack_state u parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)by exact(conj Stack Handles).
assert(L:indexed_lookup_layout u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr & Al & Max & _).
refine(runtime_lookup_layout_frame en u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
_ Ptr Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl)).
destruct Rows as(H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(reserved_log_facts u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia) Logs)as(Own & Floor).
pose proof Layout as(_ & _ & _ & BsEnd & _).
assert(Single:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ destruct C as(other & Tabs & Frames);exists other;split;[exact Tabs|].
intros p r [Eq|[]];apply (Frames p r);left;exact Eq. }
destruct(packet_avoids_cache u bs tx msg fence first [(parent,previous)] parent previous world item hp Ptr
ltac:(lia) ltac:(lia) Live Placed Loc Single (or_introl eq_refl) Logs (Clear previous))as(Fit & ApartPacket).
set(R:=fun a=>beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a \/extra_cache_word en bs a).
assert(Sites:owned_merge_log u parent R /\repayment_union_sites u R).
{ refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
((parent,previous)::rest) C (or_introl eq_refl) Pk M Fr Gap Ch I Own Floor hp old fresh warm L
(extra_cache_word en bs) R (fun a A=>A) Fit _ _).
- intros l d cap Slot D K Sm H;apply ApartPacket;right;exists l,cap;auto 8.
- intros b len Seg;apply ApartPacket;now left. }
destruct Sites as(Log & Union).
assert(Entry:owned_merge_log en parent R).
{ destruct Log as(l & data & count & cap & Slot & Vec & Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(success_layout_away u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [[B|B]|A];[|left;lia|left;exact(Fit a A)].
exact(parent_log_band u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm parent Layout Fr a B). }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[[Read| ->]|Early]|A].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: try pose proof(Fit a A).
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|lia]|
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]]. }

exact(success_body_owned_log_frame u en z parent child hp rv R M Visit Fr Gap (proj1(proj1 I)) (proj1(proj1 I)) Ch'
Ptr Limit Band (or_introl(or_introl(or_intror eq_refl))) Away Entry Union Run).
Qed.


End Body.
End Qz35d5.

Module Qz35d6.
Import Qz84d Qzd81.
Import Qz89e Qzc45 Qz819 Qza12 Qz848 Qzb Qz1a0.
Import Qz18c4 Qz18c6 Qzf0f Qzd7b Qz145a Qzc42 Qza0c Qz2db8.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qz12c Qzd Qz788 Qz190f Qz1cfd Qz1b78 Qz2daa Qz12dc Qzd7d Qz13c3 Qz45e Qz96 Qz136 Qz2dba Qz2dbc Qz13c4 Qzc4 Qze0d Qzd9f Qz26 Qzd6c Qz377 Qz483 Qz1e Qz959 Qz869 Qz2ef Qz7ca Qz36b Qz81c Qzd78 Qz95a Qz375 Qz118d Qz1dd Qz30f Qz1d0 Qz2db7 Qza0 Qz1a8b Qz35a1 Qz35a2 Qz190a Qz18bb Qz18c0 Qz1b47 Qz18d5 Qz2db8 Qz2db9 Qz1c5e Qz1e3 Qzf Qz819 Qz15 Qz1a0 Qzdfe Qz13c7 Qz1e2 Qz1b46 Qz1847 Qz18b3.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz359e Qz35a6 Qz30e8 Qz192c Qz1e91 Qz1f0b Qzd80 Qzf20 Qza0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qz2db8 Qz1905 Qz35a7 Qz2dbf.


Import Qz1210 Qz176f Qz2cad Qz18d2 Qz1605 Qz1a0.

Definition lookup_kept (s t:S) bs tx msg (owns:word 64->N->Prop):= (forall h old fresh warm,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s h owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).

Lemma commit_rows_lookup (s t:S) bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
lookup_kept s t bs tx msg owns ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Ptr Top Span D B Ts Keep Read (Storage & bound & Hb & Seed).
destruct(runtime_group_snapshot s bs tx msg fence first h owns R Ptr)as(os & fs & ws & Bl & Tx & Warm & Gr & _).
pose proof(Read h os fs ws Ptr Bl Tx Warm Gr)as Rows.
pose proof R as(h0 & _ & _ & _ & H & _ & _ & Bt & Tf & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
{ refine(carried_storage_before s t tx fence Storage D Ts _);intros;apply Keep;lia. }
exists top;split;[exact Top|refine(raise_account_row t tx h top _ Span)].
apply(creation_account_row_frame s t tx h Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt h);pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h h q r Rq (fresh_instance_is_reusable s h r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg(conj Lo Hi))).
Qed.

Theorem transfer_fields_lookup (s t:S) bs tx msg fence first addresses h top frame (reg:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first reg ->
heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
lookup_kept s t bs tx msg reg ->gas_cell t frame 112=gas_cell s frame 112 ->
transfer_fields s msg tx fence frame addresses ->transfer_fields t msg tx fence frame addresses.
Proof.
intros R H T Span D B Ts Low Read Link (C & Slot & Src & Dst).
split;[exact(commit_rows_lookup s t bs tx msg fence first reg h top R H T Span D B Ts Low Read C)|].
split;[now rewrite Link|].
destruct(runtime_group_snapshot s bs tx msg fence first h reg R H)as(os & fs & ws & Bl & Tx & Warm & Gr & _).
pose proof(Read h os fs ws H Bl Tx Warm Gr)as Rows.
pose proof R as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
assert(Word:forall i,i<=168 ->gas_cell t msg i=gas_cell s msg i).
{ intros i Hi;unfold gas_cell;apply Rows;right;right;left;unfold contained_word.
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
rewrite(Word 16 ltac:(lia)),(Word 32 ltac:(lia));auto.
Qed.
End Qz35d6.

Module Qz35d7.
Import Qz21cc.
Import Qz13fc Qz14fd.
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
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.
Import Qz192b.
Import Qz35d4.
Lemma success_cache_kept (start s t:S) hp top bs pl rows n bo arr tx log buf msg fence first packet
:
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,extra_cache_word s bs a ->memory t a=memory s a) ->
preserves_reservations s t bs tx msg fence first ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof(heap_fold s hp h H Ptr)as ->.
assert(New:live_cache t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low
(cache_regions_frame s t hp top world item Old (proj1 Grow) W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz35d7.

Module Qz35d8.
Import Qz11e9.
Import Qz331e Qz1210 Qz1723.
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
Import Qz2e9 Qz1f6b Qz1f69 Qz1f6a Qzd Qzb Qz197b Qz12dc Qz2d7 Qz136 Qz1b20 Qzd9f Qz2056 Qz120e Qz483 Qz1212 Qz1e Qzee9 Qz1af3 Qz95a Qz1af6 Qz30f Qz1d0 Qz3212 Qz18bb Qz1ba7 Qzf Qz1029 Qz1afe Qz1af0 Qz496 Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzf0e Qz308c Qz3072.
Import extra.
Import SourceSemantics.

Import Qzd80 Qz18b7 Qz1a70 Qzd77 Qz2d0 Qzef0 Qz2ec8 Qz307e Qz18d2 Qza01 Qz848.
Import Qz35d5 Qz35d7 Qz30e2 Qz30e8 Qz3595 Qz1cd1 Qz13fc.
Import Qz1978 Qz1b4f Qz1b50 Qz192b Qz1b51 Qz18bb Qzd81 Qza12 Qz819 Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz2ef Qz30f Qz1029 Qzb Qz12dc Qz12c Qz136 Qz9b Qz3c6 Qz1a0 Qzd.
Open Scope N_scope.
Import Qz192b Qz1aef Qzed Qz1c6 Qzd9f Qz2d7 Qz257 Qz1b4e.
Import Qz1b55 Qz1afe Qz1afd Qz496 Qz96 Qz248 Qz1b52.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qz257.entry_ok key merge_allow)(functions guestAst) &&
Qz257.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qz331e Qz3344 Qz3302 Qz1e3 Qz9b Qz331f Qz2068 Qz1ebd Qz377 Qz11e9 Qz1723 Qz18d2.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma ordinary_success (start en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
Qz1d0.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links call ->
covered_reads dir (w2n arr+128) (w2n tx) owns call ->
forall ev,active_child x ev ->
(frame_record ev ->history_parent_packet bs tx msg fence first x ev) ->
(forall previous,packet_cache_gap msg x [(ev,previous)]) ->
creation_cache call bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start call bs arr tx msg fence first packet ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
creation_cache z bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_ & _ & _ & ew & _ & _ & _ & _ & _ & M & Ev & Cur & _ & Slot & _ & Placed & Low & High & _ & _ & _ & _ & _ & _ & _ & Emp & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:has_word x(strlit "child")child /\active_child x parent /\site=incorporate_success_call).
{ destruct(finish_incorporate_message_reach en x site args Lex Here)as[Arm|(ds & P & _ & Switch & _ & -> & Eq)].
- destruct(finish_incorporate_creation en x site args Lex Here Arm)as(sn & mid & ds & v & _ & _ & _ & _ & P & _ & Switch & _ & -> & Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child en ds P);exact Ev.
- split;[unfold has_word;rewrite(dispatch_child en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch & Actual & ->).
unfold active_child in Actual,Active;rewrite Actual in Active;injection Active as <-.
destruct Here as(_ & <-).
destruct(quiet_call_finishes_as_return x z (strlit "incorporate_child_on_success") _ body ls rt r (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
assert(Name:has_word call(strlit "child")child).
{ pose proof Enter as(vs & A & Lk & _);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lk)as(m & -> & Lm & _).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:lookup_handles x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
{ exact(preserve_reservations_frame call x bs tx msg fence first eq_refl _
(runtime_table_restriction call bs tx msg fence first owns _ Cover (proj1(proj1 R)))). }
split.
- exact(receipt_lookup_indexes x _ _ _ _ _ _ _ _ _ _ _ _ Rx (caller_table_links_frame call x eq_refl (proj2 R)) KeyGap).
- split.
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 152 20 24 4)(or_introl eq_refl)).
+ exact(runtime_handle_order x bs pl rows n bo arr tx log builder msg fence first Rx (Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp & old & fresh & warm & L).
change(owned_rollback_layout call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Lim & _).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached incorporate_success_call x success call)by exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(checked_success_heap_growth success call z hp _ (proj1 body_checks) Mx H Al Lim Body Logic.I)as(top & Stop & Align & Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(ordinary_success_cells bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles (Packet Placed) Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key Inc)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qz257.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(success_registered_cells call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L (proj1 R) (proj2 R) Reads Stop Align Grow Keys Dom Byte (fun a A=>Keep a (or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet
H Stop Align Grow Dom Byte (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) _
(fun a A=>Keep a (or_intror A)) _ Cold Exit).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (success,call) (proj1 Mx) eq_refl _ _ Body).
+ refine(layout_reservations call z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp top old fresh warm _
Stop Align Grow (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte _).
* destruct L as(Ptr & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
unfold runtime_lookup_layout;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready & Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
* intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.
End Qz35d8.

Module Qz35d9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1eb9 Qz1ebb Qz1029 Qz1c9c Qz102a Qz1c9b Qz1038 Qz18f Qz477 Qz2d9 Qz4a4 Qz2d7 Qz1223 Qz12c Qz12a Qz136 Qzd9f Qz30f Qzef0 Qzeec Qz1e Qzf0e Qz2d0 Qz1a0 Qzf Qzd Qz1d0 Qz314 Qzb Qz2ef Qz1e3 Qz2c0 Qz769 Qz11ad.
Import Qz1ebc Qz22 Qz1c6b Qz1ebd Qza0.


Import Qz2039 Qz1eba Qz2038 Qz4a2 Qz49c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma merge_creation_clean {F}(e u:state 64 F) q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
gas_cell u child 160=panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0 & w0z & D0 & T0 & C0).
pose proof(Qz1029.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(dispatch_unique e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as <-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(dispatch_child e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here| |exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq & ->).
lazymatch type of ATest with eval ?y _=_ =>
assert(K:has_word y(strlit "child")child)by
(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(child_gas_load 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(child_gas_load 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(read_cell_word _ _ _ _ (Qzb.increment_eval y _ _ (n2w 160) K) E)as W
end.
injection ATest as <-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+ apply bool_decide_spec in Z;subst err;exact W.
+ vm_compute in Failed;discriminate.
Qed.
End Qz35d9.

Module Qz35da.
Import Qz30f.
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
Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz3302 Qz3342 Qz13fc Qz2ef Qz1e3 Qz1029 Qz1ebb Qz33d Qz477 Qz2056 Qz2054 Qze0d Qzf17.
Import Qz3343 Qz118b Qz12c Qze32 Qz1189 Qz116e.
Import Qz35d9.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered := (covered_reads dir lo (w2n tx) owns).


Lemma switch_caller (s t:state 64 F):
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
caller_table_links s ->caller_table_links t.
Proof.
intros M X Byte Mem Keys Links bs0 tx0 B T.
pose proof(eq_trans(proj2 X)(eq_sym(proj2 M)))as Dom.
rewrite Keys in B,T by discriminate.
destruct(Links bs0 tx0 B T)as(Fl & Fields & hp & r & H & (D & Cell) & R & W).
split;[apply(transaction_field_floor_frame s t tx0 Fl);intros;unfold gas_cell;now rewrite Mem|split].
- intros spec I;destruct(Fields spec I)as(h & q & P & G & Ready).
exists h,q;split;[unfold heap_ptr_at;rewrite Keys by discriminate;exact P|].
split;[unfold gas_cell;now rewrite Mem|exact(truncate_row_data s t h q Mem Dom Byte Ready)].
- exists hp,r;split;[unfold heap_ptr_at;rewrite Keys by discriminate;exact H|].
split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|exact(conj(truncate_row_data s t hp r Mem Dom Byte R)W)].
Qed.

Lemma success_switch (en x:state 64 F) site args:
mapped en ->covered en ->caller_table_links en ->
lreach Qz33d.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
caller_table_links mid /\covered mid) ->
caller_table_links x /\covered x.
Proof.
intros M C Links At Here Pre.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qze0d.reached_byte_order _ _ _ _ Path)as Byte.
destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(merge_creation_clean en x site args kid A At Here Arm). }
destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
unfold gas_cell in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L & Cov).
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
pose proof(mapped_preserved _ _ _ _ Run S)as Y.
assert(B:be (set_var (strlit "empty") v ds)=be mid).
{ rewrite Byte,(Qzf17.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)). }
exact(conj(switch_caller mid (set_var (strlit "empty") v ds) Y X B Mem Keys L)(covered_switch dir tx lo owns mid (set_var (strlit "empty") v ds) Y X B Mem Keys Cov)).
- exact(conj(switch_caller en ds M X Byte Mem Keys Links)(covered_switch dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qz35da.

Module Qz35db.
Import Qz30f.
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
Import Qz18b7 Qzd77 Qz47d Qz190f Qz174c Qz1935 Qz1e Qza0 Qz3315 Qz1a95 Qz30e2 Qzf Qz819 Qz1a0 Qz18b3.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qz3302 Qz3342 Qz13fc Qz2ef Qz1e3 Qz1029 Qz1ebb Qz33d Qz477 Qz2056 Qz2054 Qze0d Qzf17.
Import Qz3343 Qz118b Qz12c Qze32 Qz1189 Qz116e.
Import Qz1cd5 Qz1b21 Qz1f6e.
Import ListNotations.
Lemma switch_gap {F}(s t:state 64 F) msg frames:
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
packet_cache_gap msg s frames ->packet_cache_gap msg t frames.
Proof.
intros M X Byte Mem Keys Gap w item Live p q In b len Alloc.
assert(Old:live_cache s w item).
{ destruct Live as(h & H & A & Cap & Low & Ready).
exists h;split;[unfold heap_ptr_at;rewrite <-Keys by discriminate;exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame t s h h w item Ready (N.le_refl _) _
(eq_trans(proj2 M)(eq_sym(proj2 X))) (eq_sym Byte) _)))).
- symmetry;apply Keys;discriminate.
- intros;now rewrite Mem. }
refine(Gap w item Old p q In b len _).
unfold packet_allocations,relocated_segment,gas_cell in *;now rewrite Mem in Alloc.
Qed.

Import Qz35d9.
Lemma success_packet_gap {F}(en x:state 64 F) site args rec parent msg:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell en rec 0=panSem.Word parent ->(forall prev,packet_cache_gap msg en [(parent,prev)]) ->
lreach Qz33d.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
forall prev,packet_cache_gap msg mid [(parent,prev)]) ->
forall e,FLOOKUP(globals x)(strlit "ev")=Some(ValWord e) ->forall prev,packet_cache_gap msg x [(e,prev)].
Proof.
intros M Cur Slot Old At Here Pre e Active prev.
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qze0d.reached_byte_order _ _ _ _ Path)as Byte.
destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & Switch & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(merge_creation_clean en x site args kid A At Here Arm). }
destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & Switch & Keys & -> & _).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite (Switch rec parent Cur Slot)in Active;injection Active as <-.
unfold gas_cell in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
refine(switch_gap mid _ msg _ (mapped_preserved _ _ _ _ Run S) X _ Mem Keys (Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(Qzf17.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)).
- rewrite (Switch rec parent Cur Slot)in Active;injection Active as <-.
exact(switch_gap en ds msg _ M X Byte Mem Keys (Old prev)).
Qed.
End Qz35db.

Module Qz35dc.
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
Import Qzd80 Qz21dd Qz2780 Qz2482 Qz276c Qz251e Qz1a70 Qz1a82 Qz23b2 Qz231f Qz1f71 Qzd77 Qz12c Qzd Qzb Qz190f Qz477 Qz33d Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza0 Qza1 Qz333c Qz334b Qz333a Qz3322 Qz2ea1 Qz2ea3 Qz1a8b Qz2ec7 Qz1ba7 Qz1b21 Qzd81 Qz1a68 Qzf Qz819 Qz352 Qz35c Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Import Qza01 Qz3075.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.

Import Qz334d Qz332d.

Import Qz35d0 Qz35d1 Qz35d2 Qz331b Qz3302 Qz1029 Qz2ea2 Qz2481 Qzf1f Qz2068.

Import Qz35c7 Qz2482.

Lemma successful_creation_return (en sn mid:T) child rec parent prev
bs pl rows n bo arr tx log buf dir floor msg fence first (owns:word 64->N->Prop):
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->
creation_journal_bounds bs tx log bo arr floor ->
caller_table_links en ->child_message_links en child msg ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
runtime_tables_owning en bs tx msg fence first owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->has_word sn(strlit "kind")(n2w 2) ->
has_word sn(strlit "child")child ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->gas_cell mid child 160=panSem.Word(n2w 0) ->
exists message,returned_deposit en en mid child message /\
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target).
Proof.
intros Facts (ev & slot & p & Ev & Slot & _ & _ & _ & kind & pm & Tag & Field & Target)
Bounds Links Child Seed Tables Sizes Read Lex Eq K Ch Run Clean.
destruct Facts as(_ & _ & _ & empty & _ & _ & _ & _ & _ & M & A & Cur & _ & _ & Fr &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
unfold active_child in Ev;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Slot;injection Slot as <-.
destruct(creation_record_locals en sn rec kind pm Cur Tag Field Lex)as(Kind & Msg).
unfold has_word in Kind;rewrite K in Kind;injection Kind as <-.
destruct(classic(gas_cell sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
2:{ exfalso;exact(proj1(failed_creation_covered en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Read Eq K Ch Dirty Run)Clean). }
destruct(deposit_frames _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) (proj1 M) K Ch Msg Zero Run)
as(d & done & Site & C & N & Same & [(rv & Exec & End)|(err & h & final & Exec & _ & Err & H & Handler & End)]).
- assert(Z:gas_cell en child 160=panSem.Word(n2w 0))by(exact(eq_trans (f_equal(fun a=>gas_cell a child 160)(eq_sym Eq)) Zero)).
exists pm;split;[|exact(Target eq_refl Z)].
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exfalso;exact(proj1(caught_creation_covered en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed Tables Read Eq Run (eq_trans Same Eq) Exec H Err Handler End)Clean).
Qed.
End Qz35dc.

Module Qz35dd.
Import Qz3327.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzb Qz190f Qzd7d Qz186a Qz1e Qz2ef Qz1ea6 Qz81c Qz1d0 Qza14 Qz3325 Qz1a8b Qz3326 Qz2da4 Qz18bb Qz18c0 Qz1e3 Qzf Qz819 Qzdfe Qz89e Qz18b3.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate guest_table guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes /\caller_table_links s).

Lemma ordinary_code_updates_low:
mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n watch+8<=w2n bs ->contained_word b l watch ->
history_code_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
history_hashed_sites root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At (key & Address & OwnedKey) Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=add_interval owns hash top).
set(reg:=fun st:state 64 F=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x /\caller_table_links x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:has_word site(strlit "addr")key)by(unfold has_word;rewrite Addr;exact Address).
refine(proj2(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj (conj Init Links) eq_refl))).
- intros x y E ((R & W) & Prev);split;[|now rewrite (f_equal memory E:memory y=memory x)];split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame x y E W).
- intros x ((((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys ((R & W) & Prev);split.
2:{ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as <-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ exact(payment_runtime_frame x y bs tx msg fence first wide hp next (proj1 R) Frame W).
- intros x out v tab desc Visit Tab Key Val Slot ((R & Prev) & Word0) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
destruct(payment_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) Q Tab Key Val R Run Prev)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch (or_introl Owned0) Cell);[exact Word0|destruct Geo as(BL & _);lia].
- intros body x out v Kind Visit K (R & Word0) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide (fun b n O=>or_introl O) body x out v key Kind
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia))as(New & Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Updates.
End Qz35dd.

Module Qz35de.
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
Import alignment.
Import panLang.
Import Qzd80 Qze0e Qz18b7 Qz1518 Qzd77 Qz12c Qzd Qz17be Qz190f Qzd7d Qz1b8 Qz96 Qz1e Qz2d9d Qz2ef Qza14 Qza0 Qz1a8b Qz3328 Qz1a8a Qz3329 Qz18bb Qz2da0 Qz18c0 Qz2da1 Qz819 Qza01 Qz848 Qz1a0 Qzdfe Qz89e Qz190b Qz18b3.
Import Qz1e8c Qz1ec1 Qzf20 Qz18d2 Qz9b.
Open Scope N_scope.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem ordinary_clear_low {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size /\contained_word region size watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room (J & Cap) Geo Buf End watch Below (region & size & Held & Piece) Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qze0e.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).

set(P:=fun s:state 64 F=>reg s /\caller_table_links s /\gas_cell s tx 32=gas_cell en tx 32 /\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0 & B0 & _ & C0);exact(conj(conj A0 B0)C0)).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E (R & W & Cell & Kept);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(caller_table_links_frame s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte (R & W & Cell & Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W)|unfold gas_cell;rewrite Mem;auto].
- intros b u v value Kind At Eval (R & W & Cell & Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|split;[exact(payment_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ now rewrite(Cells region size watch Held Piece). }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52))) Low ltac:(lia) OwnKey G D B Cells).
* split.
{ pose proof(proj1 R)as(hp & o & f & w & H & _).
assert(Next:heap_ptr_at v hp)by(unfold heap_ptr_at;now rewrite G).
refine(payment_links_window u v bs tx msg fence first hp hp owns key 64 0 (proj1 R) H Next (N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey) _ _ D B (N.le_0_l _) (or_introl eq_refl) _ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|left;lia]].
unfold gas_cell;rewrite Cells;[exact Cell|right;lia].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(now rewrite Cell).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(payment_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
Tab Arg R Eval W)as(Rt & L & Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ rewrite(Cells region size watch Held Piece);[exact Kept|lia]. }
unfold gas_cell;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold contained_word;lia|lia].
Qed.
End Qz35de.

Module Qz35df.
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
Import alignment.
Import panLang.
Import Qzd80 Qz18b7 Qzd77 Qzd Qz1908 Qz1909 Qzb Qz190f Qzd7d Qz1e Qz2ef Qz81c Qz1d0 Qza14 Qz1a8b Qz3326 Qz18bb Qz18c0 Qz2cb2 Qz1e8d Qz1a0 Qzdfe Qz89e Qz190b Qz18b3.
Import Qz819 Qza0.
Import Qz1e8c Qz1ec1 Qzf20 Qz18d2 Qz9b.
Open Scope N_scope.

Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Theorem ordinary_commit_low {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size /\contained_word region size watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->caller_table_links u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v /\caller_table_links v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->(reg t /\caller_table_links t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room (J & Cap) Geo watch Below (region & size & Held & Piece) Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s /\caller_table_links s) /\memory s watch=memory en watch).
refine(observed_commit_return en t P ret Map Run _ _ _ (conj (conj Init Links) eq_refl)).
- intros s z E ((R & W) & Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(caller_table_links_frame s z E W).
- intros s z Ms Data Dom Byte ((R & W) & Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(payment_runtime_frame s z bs tx msg fence first owns h h (proj1 R) Fr W).
- intros b u v value Kind At Eval ((R & W) & Kept).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(runtime_tables_with_packet u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop
(runtime_table_restriction u bs tx msg fence first owns base Base (proj1 R)))as Layout.
destruct Kind as[->| ->].
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
destruct(commit_jset_operands en u tx Code At Ts)as(tab & arg & val & _ & Slot & Tab & Key0 & Value).
pose proof(modify_state_commit_journal_key en u key Code Key At)as Ku.
change(has_word u(strlit "key")key)in Ku.
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code At)as Bind.
assert(Names:creation_journal_names u log).
{ split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(payment_mutable_jset u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns commit_account_spec tab key val value
(path_mapped _ _ _ _ Map At) Base Names Geo ltac:(unfold tx_rows,commit_account_spec;cbn[List.In];tauto)
ltac:(unfold commit_account_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt & L & Cells).
split;[exact(conj Rt L)|].
rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(Above & _);lia].
+ destruct(Clear u v value At R W Eval ltac:(lia))as(New & Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qz35df.

Module Qz35e0.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzb Qz2d98 Qz1904 Qzd7d Qz45e Qz26 Qz1e Qz2ef Qz7ca Qz81c Qz1dd Qz1d0 Qz3206 Qz18fe Qz18bb Qz2d99 Qz1e3 Qzf Qz819 Qz15 Qz18e7 Qz1847 Qzd22 Qzd2e.
Import Qzdfe Qz1a0 Qz9b.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem ordinary_read_low (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz15.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch deploy).
{ split.
- exact(creation_read_setters deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Bounds a W)as(L & Order).
destruct(under_output_nibble input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet (w2n stop-w2n packet) ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Updates as(Sets & Wit).
enough(Both: Q mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns (fun _=>False) Room (Included _ _ (or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qz2d99.pre_getter_checked])
Q mid val _ _ _ Me Run Time _ Init (fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R) a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R) a W)(Prev a W)).
- split.
+ intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+ intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qz35e0.

Module Qz35e1.
Import Qz35de Qz35df Qz35e0.
Import Qz3206.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz18b7 Qzd77 Qzd Qzb Qz190f Qzd7d Qz186a Qz45e Qz26 Qz1e Qz34d Qz2ef Qz7ca Qz1ea6 Qz81c Qz1d0 Qza14 Qz3208 Qz3209 Qz33e0 Qz1a8b Qz3326 Qz2da4 Qz18bb Qz18c0 Qz2d96 Qz18d5 Qz2d99 Qz1e3 Qz1ea1 Qz15 Qz1a0 Qz89e Qz1847 Qz18b3 Qz9b.
Import Qz1e45 Qz33e1 Qz33e2 Qza01.
Import Qz1580.
Open Scope N_scope.

Import alignment.
Import Qz96 Qz12c.

Import Qz332a Qz332b Qz3327 Qz3404 Qz819 Qzf.
Local Opaque evaluate guest_table guestAst.

Theorem ordinary_accounts_low input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached Qz15.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->contained_word region size watch ->
w2n watch+8<=w2n bs ->w2n sponge_frontier<=w2n watch ->input_nibble_order start watch ->
history_code_accounts root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low Early Order.
intros wide More body x out v key Kind Get Name Query (R & Prev) Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(creation_journal_reached root entry _ x log (proj1 M) Stable To J)as Names.
refine(ordinary_commit_low x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To) Name Query Sub Room Names Geo watch Low (ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell))) _ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0 & Out & Sub0).
destruct(output_storage_key_binding input ctxt s0 k out0 _ u D Out (reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached root entry _ u log (proj1 M) Stable AtU J)as Ju.
exact(ordinary_clear_low u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU) Sub Room Ju Geo Buf0 KeyEnd watch Low (ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell))) Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:under_output start (function_body guestFn_get_account)x).
{ destruct Packet as(out0 & Out & Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia) Room Sub (ex_intro _ key(conj Name Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) x lower bs tx msg fence first wide key (path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R Prev).
- pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & TF & FM & _).
destruct(ordinary_read_low _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v (fun a=>a=watch)
D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub (ex_intro _ key(conj Name Query))
ltac:(intros q ->;exact(conj Early Order)) ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell]) R)as(_ & Keep).
exact(Keep watch eq_refl).
Qed.
End Qz35e1.

Module Qz35e2.
Import Qz21cc.
Import Qz13fc Qz14fd.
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
Import Qzf0f Qz848 Qza0f.

Import Qz3331 Qz3302 Qz316d Qz1723 Qz18bb Qz18b3 Qzd74 Qz1f69.
Import Qz3344 Qz3342.
Import Qz1ce7 Qz34bf Qzd77 Qzd80 Qz170b.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qza12 Qz15d0 Qz1cd5 Qz1f0b Qz30e8 Qz3595 Qz20f7 Qz1f5c Qz1314 Qz3124 Qzc46.
Import Parameters.


Import Qz35d6 Qz2cad Qz1a70 Qz18d2.
Import Qz192b.

Import Qzc42 Qz130e.
(* A preserving writer may change the heap pointer. The protected order
   array itself bounds the table at the new pointer. *)
Lemma cache_after_reserved_writes (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet:
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
preserves_reservations s t bs tx msg fence first ->
(forall more,runtime_tables_owning s bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->contained_word b l watch ->
memory t watch=memory s watch) ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory t a=memory s a) ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h & Ptr & _ & _ & Low & Old).
pose proof Old as(Name & (_ & Slot) & _ & Fit & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:cache_placed t world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Fit).
intros;apply Below;lia. }
assert(New:live_cache t world item).
{ destruct(Frame _ Group)as(top & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(array_capacity(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8) _))).
right;right;right;right;right;auto. }
assert(R:witness_storage_cache s top world item).
{ destruct Old as(Nm & Slot0 & Size & Older & Base & Width & Wide & Half & Ak & An & Ao & _ & Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low
(cache_regions_frame s t top top world item R (N.le_refl _) W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold contained_word in C;lia.
- destruct(Gap b len Seg)as[Early|Late].
+ pose proof(instance_span s h item b len Ready Seg).
apply Below;unfold contained_word in C;lia.
+ exact(Upper _ Group b len a (or_intror(or_intror Seg)) Late C). }
split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz35e2.

Module Qz35e3.
Import Qz35dd Qz35e1 Qz359c Qz1cd1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qz1c13 Qz190f Qz45f Qzd7d Qz45e Qz26 Qz1e Qz7ca Qz81c Qz1d0 Qz2ea1 Qz33e3 Qz33e0 Qz3206 Qzf Qz15 Qza01 Qz1847.
Import Qz33e4 Qz3405 Qz3327 Qz3325 Qz3324 Qz18bb Qzf20 Qz819 Qzb Qz1a70 Qz18d2.
Import Qzd Qz18b3.
Import Qz1a0 Qz9b Qz2ef.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz35e2 Qz35ca Qz359e Qz340b Qz1cd1 Qz130e Qz257 Qz1e3 Qza0.
Import finite_map.
Import HostMemory.

Import Qz334d Qz33d Qz130e Qz18b3.
Definition ordinary_setter_low (start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=
caller_table_links y /\
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory y a=memory x a).

Theorem ordinary_setter_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start Qz33d.finish_body en ->
reached Qz15.entry_call start Qz33d.finish_body en ->w2n msg+176<=w2n packet ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower
(ordinary_setter_low start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (Reg & Links).
assert(J:journal_code Qz33d.finish_body)by(split;reflexivity).
pose proof(payment_code_publications input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (conj Reg Links))as(_ & New).
split;[exact New|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Mx.
split;[exact(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)|].
intros world (Front & _ & _ & nib & K & Bound) a Lo Hi.
assert(Order:input_nibble_order start a).
{ intros q Q;rewrite K in Q;injection Q as <-;lia. }
destruct Target as(key & region & Address & Tgt & Size & Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(combine_runtime_regions x bs tx msg fence first protected region (proj1 Reg) Tgt)as Tables.
assert(Query:owned_query 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b & l & O & FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide (n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:contained_word (n2w 88)(w2n bs+80-88) a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(history_hash_word _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) wide start a M (declaration_base _ _ _ D) Root Prefix
(Base _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
(ex_intro _ _ (ex_intro _ _ (conj Prefix Cell))) _
x y hp len rv At (ex_intro _ key(conj Address Query)) Code Len Small Range Exec Cut (conj(conj Tables (proj2 Reg))Links)).
refine(ordinary_code_updates_low _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root) Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(ordinary_accounts_low input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia) Order).
Qed.
End Qz35e3.

Module Qz35e4.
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
Import Qzd80 Qz21dd Qz2780 Qz2482 Qz276c Qz251e Qz1a70 Qz1a82 Qz23b2 Qz231f Qz1f71 Qzd77 Qz12c Qzd Qzb Qz190f Qz477 Qz33d Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza0 Qza1 Qz333c Qz334b Qz333a Qz3322 Qz2ea1 Qz2ea3 Qz1a8b Qz2ec7 Qz1ba7 Qz1b21 Qzd81 Qz1a68 Qzf Qz819 Qz352 Qz35c Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Import Qza01 Qz3075.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.

Import Qz334d Qz332d.
Import Qz35e3 Qz130e Qz3075.
Lemma normal_creation_words (start en mid last:T) child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(Qz33d.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
caller_table_links mid /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a) /\
(forall b len,owns b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall a,contained_word b len a ->memory mid a=memory en a) /\
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a).
Proof.
intros M A Fr (fp & top & Fp & Sp & Le & Top) Links Owned Room Reg Publish Upper LowKeep Run Time Ret (target & Read & Above0 & Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp & os & fs & ws0 & H & Al & Cap & _).
destruct(returned_setter_credit en en mid child message hp Fr M A H Cap Ret)
as(c & x & y & rv & len & key & At & Debit & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->gas_cell x message 32=gas_cell en message 32).
{ intro Above;unfold gas_cell;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia. }
assert(Tgt:payment_code_target bs tx msg fence first x).
{ rewrite (Msg Above0),Read in Cell;injection Cell as ->.

destruct(payment_reserved_query en bs tx msg fence first key Held)as(wide & Tables & Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(reserved_tables_across_older_frame en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
{ refine(registered_table_heap_frame en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_return_time _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
pose proof(payment_runtime_frame en x bs tx msg fence first owns _ _ R Step Links)as Lx.
destruct(LowKeep x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(Ly & _ & Low).
destruct(Upper x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(_ & Above).
pose proof R as(h0 & _ & _ & _ & H0 & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
split;[exact(caller_table_links_data y mid MG D B Ly)|].
split.
- intros world Space a Lo Hi;rewrite(f_equal fst MG:memory mid=memory y), (Low world Space a Lo Hi).
exact(table_older_words _ _ _ _ Step a ltac:(lia)).
- split.
+ intros b k O Early End a Fit;rewrite(f_equal fst MG:memory mid=memory y), (Above owns (proj1 Rx) b k a O Early Fit).
unfold contained_word in Fit;exact(table_older_words _ _ _ _ Step a ltac:(lia)).
+ intros a AboveChild.
pose proof(proj1 Fr)as Base.
assert(Order:history_order x a).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|lia]. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx) a ltac:(lia) Order)as(_ & Keep).
rewrite(f_equal fst MG:memory mid=memory y),Keep.
apply W;[lia|].
intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite (frame_slot_offset child i) in Eq by lia;lia.
Qed.
End Qz35e4.

Module Qz35e5.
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
Import Qzd80 Qz21dd Qz2780 Qz2482 Qz276c Qz251e Qz1a70 Qz1a82 Qz23b2 Qz231f Qz1f71 Qzd77 Qz12c Qzd Qzb Qz190f Qz477 Qz33d Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza0 Qza1 Qz333c Qz334b Qz333a Qz3322 Qz2ea1 Qz2ea3 Qz1a8b Qz2ec7 Qz1ba7 Qz1b21 Qzd81 Qz1a68 Qzf Qz819 Qz352 Qz35c Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.
Import Qza01 Qz3075.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qz80b Qz251f Qz251e Qz2520 Qz2044 Qz12c Qzd Qzb Qz96 Qz136 Qze0d Qzd9f Qz483 Qz1e Qz17aa Qz2ef Qz81c Qz1d0 Qza14 Qza1 Qz1a8b Qz18bb Qz1e3 Qzf20 Qz819 Qz2586 Qz1a0 Qzdfe Qz18b3 Qz9b.

Import Qz334d Qz332d.
Import Qz35e3 Qz130e Qz3075.
Import Qz35e4 Qz3087 Qz3302 Qz3342 Qz25e9 Qz1cd5 Qz3595 Qz30e2 Qz1f5c Qz1cd1 Qz13fc ProtectedGlobal Qz257 Qz477 Qz13fa.
Lemma returned_merge_inputs (start en sn mid last:T) parent child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(Qz33d.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,gas_cell en message 32=panSem.Word target /\
w2n child+280<=w2n(message+n2w 32)%w /\reserved_address_key en bs tx msg fence first target) ->
state_frame sn=state_frame en ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
process_cache_exit start en bs arr tx msg fence first packet ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
(forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,live_cache t w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg t [(parent,previous)]) ->
(forall previous,packet_cache_gap msg mid [(parent,previous)]) /\
caller_table_links mid /\covered_reads dir (w2n arr+128) (w2n tx) owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(normal_creation_words start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller & Below & Band & High).
assert(Ms:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal (@globals _ _) Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w & item & region & bytes & _ & _ & _ & _ & Space & Place & Cache & _).
pose proof Cache as(_ & _ & _ & _ & _ & Key & (_ & Slot) & _ & RoomW & _).
pose proof Curr as(_ & _ & _ & _ & _ & Key0 & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init)(creation_finish_prefix,sn)(proj1 Ms) eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as <-.
assert(Same:item=row).
{ apply(descriptor_same en mid w item row Cache Curr).
destruct Place as(lo & hi & Min & tab & _ & _ & _ & _ & EqTab & Limit & _).
unfold gas_cell in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
gas_cell mid b i=gas_cell en b i).
{ intros b i L U;unfold gas_cell;apply(Below w Space);
rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i & I & Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(deposit_prefix_growth en sn mid M Eq Exec)as(Dom & Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_ & _ & Byte & _).
refine(covered_band dir tx (w2n arr+128) owns en mid M Read _ Dom (eq_trans Byte(f_equal (@be _ _)Eq)) _ _ Band).
+ intros h H;destruct(proj1 Reg)as(h0 & _ & _ & _ & P & _ & Max & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Grow (w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top & Ptr & G & _).
exists top;auto.
+ rewrite <-Gl;refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Exec);vm_compute;reflexivity.
+ rewrite <-Gl;refine(run_keeps_key (builder_index_name false) after_builder_name _ (creation_finish_prefix,sn)(proj1 Ms) _ _ _ Exec);vm_compute;reflexivity.
Qed.
End Qz35e5.

Module Qz35e6.
Import Qz35c7 Qz1c44 Qz331b.
Import Qz3302 Qz3343 Qz3334 Qz2054 Qze0d Qzf17.
Import Qz35cf.
Import Qz18b7 Qz18b3.
Import Qzfec.
Import Qz35ca Qz2ea2.
Import Qzf53 Qz17d2 Qz1e2.
Import Qz35c4 Qz190f Qzd77 Qzd80 Qzd7d.
Import Qz35cb Qz35cc Qz3330 Qzf1f Qz19b9 Qz2b8d Qz12dc.
Import Qz1f71 Qzf58 Qz207 Qza1.
Import Qzeec Qz30f Qz487 Qzee9 Qz1977 Qz95a.
Import Qz1972 Qz17d0 Qz1c45 Qz1ebb Qz1029 Qz203b Qz3211 Qz320f Qz1b56 Qz2046 Qz3210 Qz1720 Qz197b.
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
Import Qzd80 Qz18b7 Qz1a82 Qz231f Qzd77 Qz12c Qz47c Qz47d Qzb Qz190f Qz477 Qz33d Qz474 Qz18e Qz206 Qz207 Qz36a Qz483 Qz70 Qz1e Qz2c4 Qz2ef Qz1928 Qz1d0 Qza0 Qz3313 Qz331f Qz3302 Qz3323 Qz2ea6 Qz3212 Qz2ea3 Qz3217 Qz2ea5 Qz308b Qz31a3 Qz30e2 Qz18bb Qz1e3 Qzf Qz819 Qz18b3.
Import Qz3324 Qz3325 Qz15 Qz45e Qzd7d.
Import Qz3327.
Import Qz3322 Qz2ec7 Qz1ba7 Qz1b21 Qz136.
Import Qz2ea1 Qz247e Qza14 Qz1a70 Qzf20 Qz9b Qzdfe Qzd9f Qzd.
Import Qz332d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import Qz332e Qz332f Qz2068 Qz2035 Qz2038 Qz1c6b Qz1973 Qz28a7 Qzf63 Qz3018 Qz788 Qz7ca Qz9b Qz26 Qzef0.
Local Opaque guestAst.
Import Qz35ce Qz35cd Qz359e Qz1227.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35d3 Qz334d.
Import Qz35d8 Qz331e Qz30e2 Qzd77 Qzd80 Qza01.
Import Qz35da.
Import Qz331f.
Import Qz35db.
Import Qz35dc Qz2482 Qz2ea2 Qz2586.
Import Qz35e5 Qz35e3 Qz3595 Qz1cd5.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_rows_at_entry en child rec parent prev result last:
evaluate(Qz33d.finish_body,en)=(result,last) ->lower+1<=clock last ->
covered_reads dir (w2n arr+128) (w2n tx) owns en ->
creation_journal_bounds bs tx log bo arr floor ->
history_restore_start bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b /\24<=len) ->
finish_entry_facts en child rec parent prev ->
payment_finish_frames en bs tx msg fence first ->history_order en child ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
caller_table_links en ->
child_message_links en child msg ->
history_success_packet bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower ->
(forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,live_cache t w q ->live_cache en w q) ->
forall previous,packet_cache_gap msg t [(parent,previous)]) ->
process_cache_exit start en bs arr tx msg fence first packet ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
(forall site x args ls,lreach Qz33d.finish_body en site x ->calls_here site(strlit "state_restore")args ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first (set_locals ls(dec_clock x))) ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns (fun _=>True) en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay
site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & _).
pose proof(lreach_reached _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qze0d.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:covered_reads dir (w2n arr+128) (w2n tx) owns x /\child_message_links x child msg).
{ destruct(finish_rollback_message_reach en x site args Lex Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
2:{ exact(conj(covered_switch dir tx _ owns en ds M X Byte Mem Keys Covered)
(child_message_links_frame en ds child msg Mem Child)). }
pose proof(rollback_creation_failed en x site args child Active Lex Here Arm)as Fail.
destruct(finish_rollback_creation en x site args Lex Here Arm)as(sn & mid & ds & v & At & Eq & Ch & Run & _ & Mem & _ & Keys & -> & _).
assert(Failed:gas_cell mid child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite <-Mem;exact Fail. }
assert(After:covered_reads dir (w2n arr+128) (w2n tx) owns mid /\child_message_links mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(skip_branch sn mid value Kind0 ltac:(congruence) Run).
- rewrite (proj1 Qz1c44.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(covered_same _ _ _ _ en sn Eq Covered)
(child_message_links_frame en sn child msg (f_equal memory Eq) Child)). }
destruct(classic(gas_cell sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(clean_creation_covered en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia) At Eq K Zero (eq_trans Ch Active) Run Failed).
- pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fr & _).
exact(proj2(failed_creation_covered en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Covered Eq K (eq_trans Ch Active) Dirty Run)). }
destruct After as(C & L).
split;[|exact(child_message_links_frame mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(state_frame sn));now rewrite Eq).
refine(covered_switch dir tx _ owns mid _ (mapped_preserved _ _ _ _ Run Sn) X _ Mem Keys C).
rewrite Byte,(Qzf17.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym Eq)). }
split;[exact(covered_same _ _ _ _ x call eq_refl (proj1 Site))|].
intros kid A;unfold active_child in A;rewrite Active in A;injection A as <-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en (fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & Cur & _ & ReadParent & _).
assert(Prefix:forall sn mid,lreach Qz33d.finish_body en creation_finish_prefix sn ->
state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell mid kid 160=panSem.Word(n2w 0)) ->
(forall previous,packet_cache_gap msg mid [(parent,previous)]) /\
caller_table_links mid /\covered_reads dir (w2n arr+128) (w2n tx) owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(skip_branch sn mid value Kind0 ltac:(congruence) Run).
- rewrite (proj1 Qz1c44.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(caller_table_links_frame en sn Eq Links)(covered_same _ _ _ _ en sn Eq Covered))].
intro prev0;change(packet_cache_gap msg (state_frame sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(successful_creation_return en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns
Facts Frames Bounds Links Child Seed (proj1 Reg) Sizes Covered Path Eq K (eq_trans Ch Active) Run (Clean child Active))
as(message & Ret & Target).
pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fc & _).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia) Ret Target Eq Run Exit Covered Through). }
pose proof(success_packet_gap en x site args rec parent msg M Cur ReadParent EntryGap Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl)) e Act)as Gap.
destruct(success_switch dir tx (w2n arr+128) owns en x site args M Covered Links Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller & Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns
start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End
(conj(proj1 Live)(caller_table_links_frame x call eq_refl Caller)) (covered_same _ _ _ _ x call eq_refl Reads) e Act (fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut
(conj(proj1 Live)(caller_table_links_frame x call eq_refl Caller)) e Act Fr Pop)
Gap (proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev & slot & p & Ev & Slot & _ & _ & _ & Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold active_child in A,Ev;rewrite Ev in A;injection A as <-.
rewrite Slot in K;injection K as <-;exact Record.
Qed.
End Driver.
End Qz35e6.

Module Qz35e7.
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
Import Qz13fd Qzeef Qz4d4 Qzf0e Qz256 Qzef0 ProtectedGlobal Qz2d0.

Example checked_stack_ws:forallb(preserves_key(strlit "ws") 7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem stack_phrase_ws {F} stmt(s t:state 64 F) fuel r:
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
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound (strlit "ws") 7 f ((proj1(forallb_forall _ _))checked_stack_ws f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Kx).
Qed.
End Qz35e7.

Module Qz35e8.
Import Qzd81 Qz1cd1.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Import Qz35e7 Qz35c9 Qz35e2 Qz35bd Qz359e Qz3532 Qz130e Qz257 Qz1a70 Qz196e.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma cache_frame s t:state_frame t=state_frame s ->Ready s ->Ready t.
Proof.
intros Same (A & C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.

Lemma cache_stack stmt s t fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow (Init & C);split.
- exact(account_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr (proj2 Init) Run Flow)as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B
(stack_phrase_ws stmt s t fuel r Static M Run Flow) _ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.

Lemma cache_operand s t:mapped s ->operand_heap s t ->startup_stack t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St (R & C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K & D & B & W).
pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+ now rewrite K.
+ split;[intros;now rewrite K|exact W].
Qed.

Theorem cache_account_tail input ctxt s0 k fb T chg (ext:bool) h t r lower root stack tail l (builder:Qzd77.builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz15.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h (account_lookup_body ext) en ->reached Qz15.entry_call start (account_lookup_body ext) en ->lower<=clock z ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(cache_operand h t Ms Done (proj1(proj1(proj2(proj2 Final)))) Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1 (proj1(proj1(proj2(proj2 B1)))) Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2 (proj1(proj1(proj2(proj2 B2)))) Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(cache_operand u2 l2 M2 Done (proj1(proj1(proj2(proj2 Final)))) Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3 (proj1(proj1(proj2(proj2 B3)))) Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz15.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
assert(Rows5:Ready u5).
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(bal_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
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
apply(cache_frame last l3 Ft).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia) Ben Kaddr Body (cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(cache_stack T u6 last 3 r Ct (path_mapped _ _ _ _ Ms Next) Fr Tail Lf
(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qz35e8.

Module Qz35e9.
Import Qz1dd.
Import Qz819 Qz18e7 Qzd22 Qzd2e Qz1a0.
Import HostMemory.
Import Qz1a8f Qz96 Qz12c.
Import Qz9b Qz34c3 Qz34c5.
Import Qz3206.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz18e8 Qzd80 Qzd77 Qzd Qzb Qz1904 Qzd7d Qz45e Qz26 Qz483 Qz1e Qz18ea Qz2ef Qz7ca Qz81c Qz30f Qz1d0 Qz1a8a Qz3207 Qz18fe Qz18bb Qz18d5 Qz1e3 Qzf20 Qzf Qz15 Qzdfe Qz1847 Qz18b3.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Import Qz2d98 Qz2d99.
Section ReadLinks.
Variable deploy:prog 64.

Theorem ordinary_linked_read (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached Qz15.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->
(forall (call:state 64 HostMemory.HostMemory) dst,runtime_tables_owning call bs tx msg fence first owns ->caller_table_links call ->
(gas_cell call tx 8=Word dst \/gas_cell call bs 72=Word dst) ->query_tx_key call dst key) ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(read_joint_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Included _ _ (or_intror(conj eq_refl eq_refl))) Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qz2d99.pre_getter_checked]) caller_table_links mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(payment_links_packet s t bs tx msg fence first h top owns h 0 (proj1 Reg) H T
(proj1 S) ltac:(lia) (or_intror eq_refl) B G Dom Byte (fun a Bound _=>Keep a Bound) Q).
- intros site f args x body ls rt r z -> Site Args Enter call Body Flow Cut Reg Q.
destruct(linked_getter_setters deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L & R & Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b & len & O & Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
exact(payment_witness_links child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(reached_trans _ _ _ _ _ _ Root At) Bound ltac:(lia) U P (proj1 Reg) Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(under_output_nibble input ctxt s0 k _ en child x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Bounds a W)as(L & Order).
destruct(under_output_nibble input ctxt s0 k _ en child x a D Origin At Order)as(nib2 & Key2 & Gap2).
rewrite Bound in Key2;injection Key2 as <-.
destruct(Cover a W)as(b & size & O & (Lo & Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet (w2n stop-w2n packet) ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End ReadLinks.
End Qz35e9.

Module Qz35ea.
Import Qz35dd Qz35e1 Qz359c Qz1cd1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qz1c13 Qz190f Qz45f Qzd7d Qz45e Qz26 Qz1e Qz7ca Qz81c Qz1d0 Qz2ea1 Qz33e3 Qz33e0 Qz3206 Qzf Qz15 Qza01 Qz1847.
Import Qz33e4 Qz3405 Qz3327 Qz3325 Qz3324 Qz18bb Qzf20 Qz819 Qzb Qz1a70 Qz18d2.
Import Qzd Qz18b3.
Import Qz1a0 Qz9b Qz2ef.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz35e2 Qz35ca Qz359e Qz340b Qz1cd1 Qz130e Qz257 Qz1e3 Qza0.
Import finite_map.
Import HostMemory.

Import Qz35e9 Qz35e0 Qz34c8 Qz34c7 Qz2448 Qz265b Qz11a8 Qz33e9 Qz1723.
Theorem ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz15.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->readable_key bs tx msg fence first en key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,witness_cache_after_workspaces start world /\w2n world<=w2n a /\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n sponge_frontier<=w2n a /\input_nibble_order start a).
{ intros a (world & (Front & _ & _ & nib & K & Bound) & Lo & Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as <-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len /\contained_word b len a).
{ intros a (world & (Front & _) & Lo & Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a (world & _ & _ & Hi).
destruct(proj1 Reg)as(h & o & f & w & _ & _ & _ & B & T & F & _);lia. }
destruct Query as[Sep|Created].
- destruct(ordinary_linked_read _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg
(fun call dst R L Slot=>separated_account_query call bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first dst key
(runtime_subset call bs tx msg fence first _ owns R (fun p len H=>Included p len(or_introl H))) L Gap Slot Sep)
Bounds Cover Before Reg Links)as(R & L & Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(created_getter_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R & L).
split;[exact R|split;[exact L|]].
destruct Created as(Al & _ & X & RX & Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(join_reservations en bs tx msg fence first owns X (proj1 Reg) RX)as Both.
pose proof(created_address_owned en bs tx msg fence first key wide Both (or_intror Address) Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len /\contained_word b len a).
{ intros a W;destruct(Cover a W)as(b & l & O & Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(ordinary_read_low _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q))
(ex_intro _ key(conj Arg Held)) Bounds C (conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End Qz35ea.

Module Qz35eb.
Import Qz1dd.
Import Qz35ea.
Import Qz35dd Qz35e1 Qz359c Qz1cd1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qz1c13 Qz190f Qz45f Qzd7d Qz45e Qz26 Qz1e Qz7ca Qz81c Qz1d0 Qz2ea1 Qz33e3 Qz33e0 Qz3206 Qzf Qz15 Qza01 Qz1847.
Import Qz33e4 Qz3405 Qz3327 Qz3325 Qz3324 Qz18bb Qzf20 Qz819 Qzb Qz1a70 Qz18d2.
Import Qzd Qz18b3.
Import Qz1a0 Qz9b Qz2ef.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz35e2 Qz35ca Qz359e Qz340b Qz1cd1 Qz130e Qz257 Qz1e3 Qza0.
Import finite_map.
Import HostMemory.

Import Qz35e9 Qz35e0 Qz34c8 Qz34c7 Qz2448 Qz265b Qz11a8 Qz33e9 Qz1723.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start (function_body guestFn_get_account) en ->reached Qz15.entry_call start (function_body guestFn_get_account) en ->
evaluate((function_body guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

has_word en(strlit "addr")key ->w2n(block_key_address bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->readable_key bs tx msg fence first en key ->
lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links (Reg & Cold & Cache).
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R & L & Low).
split;[exact L|split;[exact R|]].
assert(Frame:preserves_reservations en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as Both.
destruct(ordinary_getter_words input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room (fun p l Q=>or_introl(Included p l Q)) Arg Gap Query
(conj Both(proj2 Reg)) Links)as(Rw & _).
exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_account,en) M eq_refl _ _ Run)
Frame _ (fun world _=>Low world) Cold Cache).
intros more T b len a O H (Lo & Hi).
pose proof(readable_key_reads bs tx msg fence first en key Query (proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Root U P Run Time ltac:(lia) key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End Qz35eb.

Module Qz35ec.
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

Import Qz34b8 Qz34ce Qz34bc Qz190f Qz18bb Qz18b3.
Import Qz1518.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_get_code_words (s t:state 64 F)rv:
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t /\
forall p len a,owns p len ->contained_word p len a ->
(w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(registered_key_area u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_ & _ & _ & E & _);pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t key rv M Sk Fit Run)
as[(Same & Dom & Byte)|(u & mid & At & K & Gl & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(registered_key_area s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }

pose proof(transient_query bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(owned_transaction_mark en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (table_address q) key (n2w 1) r owns spec
Cover Me (proj1 Ie)(proj2 Ie) Member ltac:(cbn;tauto) Bound Query Tab Key Val Ev)as(Done & Keep).
pose proof(transient_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin),
(Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp & os0 & fs0 & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof(block_key_above_record bs ltac:(lia))as Above.
apply Write;unfold key in *;lia.
Qed.
End Lookup.
End Qz35ec.

Module Qz35ed.
Import Qz1dd.
Import Qz35ea.
Import Qz35dd Qz35e1 Qz359c Qz1cd1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd80 Qzd77 Qz1c13 Qz190f Qz45f Qzd7d Qz45e Qz26 Qz1e Qz7ca Qz81c Qz1d0 Qz2ea1 Qz33e3 Qz33e0 Qz3206 Qzf Qz15 Qza01 Qz1847.
Import Qz33e4 Qz3405 Qz3327 Qz3325 Qz3324 Qz18bb Qzf20 Qz819 Qzb Qz1a70 Qz18d2.
Import Qzd Qz18b3.
Import Qz1a0 Qz9b Qz2ef.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import Qz35e2 Qz35ca Qz359e Qz340b Qz1cd1 Qz130e Qz257 Qz1e3 Qza0.
Import finite_map.
Import HostMemory.

Import Qz35e9 Qz35e0 Qz34c8 Qz34c7 Qz2448 Qz265b Qz11a8 Qz33e9 Qz1723.

Import Qz35ec.

Theorem ordinary_get_code_cache (start en mid:state 64 HostMemory.HostMemory) val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
evaluate(function_body guestFn_get_code,en)=(Some(panSem.Return val),mid) ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
caller_table_links en ->G en ->caller_table_links mid /\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links (Reg & Cold & Cache).
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Room Bounds en mid val M Sk Early (conj Reg Links) Run)as((R & L) & Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,runtime_tables_owning en bs tx msg fence first more ->
runtime_tables_owning mid bs tx msg fence first more /\
forall b len a,more b len ->contained_word b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations en bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(ordinary_get_code_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Included p l Q)) Room Bounds en mid val M Sk Early (conj(conj All(proj2 Reg)) Links) Run)
as((Rw & _) & Keep).
split;[exact(runtime_subset mid bs tx msg fence first more wide (proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a (or_intror O) C (or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_get_code,en) (proj1 M) eq_refl _ _ Run)
(fun more T=>proj1(Both more T)) _ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C (N.le_trans _ _ _ Hi(proj1 C))).
- intros world _ (Front & _) a Lo Hi.
refine(Low (n2w 88)(w2n bs+80-88)a _ _ (or_introl Hi)).
+ apply Included;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End Qz35ed.

Module Qz35ee.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz116d Qz1d87 Qz2250 Qz29ca Qz1a70 Qzd77 Qzd Qzb Qz1d90 Qz45e Qz26 Qz1186 Qz1183 Qz11a8 Qz116b Qz1e Qz95b Qze13 Qz2ef Qz7ca Qz1d0 Qz1170 Qzf2c Qza0 Qz33ed Qz33ee Qz33e9 Qz1e3 Qzd81 Qzf Qz15 Qza01 Qz1e2 Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz34c6 Qz34cf Qz34b8 Qz34bc Qz190f Qz18bb Qz18b3 Qz3206 Qzd7d Qzd80 Qz1847.
Import Qz35eb Qz35ed Qz359e Qz35bd Qz18b7 Qz307e Qz265b.
Section Lookup.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:creation_journal_bounds bs tx log bo arr floor.

Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
under_output start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
let Live:=fun x=>caller_table_links x /\Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
Live ex ->Live ef.
Proof.
intros D start (out & Init & Path) U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,state_frame t=state_frame s ->Live s ->Live t).
{ intros s t E (L & C);exact(conj(caller_table_links_frame s t E L)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(receipt_lookup_indexes en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset en bs tx msg fence first _ owns (proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen) ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia) ltac:(lia)
(ex_intro _ out(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ Path In)))
(Qz1e3.reached_trans _ _ _ _ _ _ At In) Body ltac:(lia) Room Cover eq_refl ltac:(lia) ltac:(lia) (or_introl(or_intror(conj Hi Fit))) Ix (proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof(proj1(proj1(proj2 Ge2))) as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.

pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2 (proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }

apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qz35ee.

Module Qz35ef.
Import Qzf0e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz1d87 Qz1d93 Qz1d9c Qz22df Qz1d8d Qz11be Qzd77 Qze14 Qz12c Qzb Qz45f Qz953 Qzfc5 Qz26 Qz120e Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qz1d0 Qza0 Qz33ed Qz33ec Qz822 Qz1e3 Qzf Qz15 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz3532.
Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Import Qz35e8 Qz35c9 Qz35e2 Qz359e Qz130e Qz257 Qz1a70 Qz196e Qzd81 Qz1cd1 Qz33ec.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l (builder:builder_region) a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ready t \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ready u /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_binding_cells h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H (proj1(proj1(proj2(proj2 Done)))) Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3 (proj1(proj1(proj2(proj2 B3)))) Init)as W3.
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3
(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_charge u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz15.entry_call start copy_warm u4).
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
{ pose proof(registered_warm_local bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR (proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(history_warm_keeps u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg & Cold & Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(copy_warm,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O) _ Cold Cache).
intros world _ (Front & _) addr Lo Hi.
assert(Base:runtime_message_tables u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88) addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End Qz35ef.

Module Qz35f0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz1d87 Qz1d9c Qz1d9f Qz21c6 Qz192f Qz11be Qze14 Qz12c Qzd Qz1c2c Qzfaa Qz1d9e Qz96 Qzfc5 Qz1bd3 Qz483 Qz1c07 Qz487 Qz1cb5 Qz1e Qz13b8 Qzeeb Qz1c25 Qz1ac2 Qz2ef Qz30f Qz1d0 Qz489 Qza1 Qz33ed Qz2e8e Qzf Qz1d85 Qze74 Qz15 Qz11ad Qz1a0 Qz1e2 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz3532 Qzf0e Qz13fa Qz13fc.
Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Import Qz35e8 Qz35c9 Qz35e2 Qz359e Qz130e Qz257 Qz1a70 Qz196e Qzd81 Qz1cd1 Qz33ec.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma ordinary_copy_expand (start x t o:S) root stack tail l (builder:Qzd77.builder_region) a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz1d0.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

assert(All:forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(run_keeps_key (strlit "bal_accounts") after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
- refine(run_keeps_key (builder_index_name false) after_builder_name _ (expand_body,u)(proj1 M) _ _ _ Body);vm_compute;reflexivity.
}
intros (W & C);split.
2:{ pose proof(proj1(proj1 C))as(hp & os & fs & wm & Ptr & _).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(expand_body,u)(proj1 M)eq_refl _ _ Body) _ C).
split;[exact All|exact Low]. }
exact(account_older bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low (proj1 Sz) W).
Qed.
End Account.
End Qz35f0.

Module Qz35f1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzeec Qz1d87 Qz1d9c Qz1d9f Qz21c6 Qz192f Qz11be Qze14 Qz12c Qzd Qz1c2c Qzfaa Qz1d9e Qz96 Qzfc5 Qz1bd3 Qz483 Qz1c07 Qz487 Qz1cb5 Qz1e Qz13b8 Qzeeb Qz1c25 Qz1ac2 Qz2ef Qz30f Qz1d0 Qz489 Qza1 Qz33ed Qz2e8e Qzf Qz1d85 Qze74 Qz15 Qz11ad Qz1a0 Qz1e2 Qzaf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import HostMemory.
Import Qz3532 Qzf0e Qz1f2d Qz1248 Qz1029 Qz785 Qz489.
Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.
Import Qz35e8 Qz35c9 Qz35e2 Qz359e Qz130e Qz257 Qz1a70 Qz196e Qzd81 Qz1cd1 Qz33ec.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s /\startup_stack s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context (h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack ((ev,rec)::tail).
Definition copy_end_ready (x:S):=
rj_inv h ev rec tail l bs tx msg fence first x /\placed_frame_buffer x ev /\Ready x.
Lemma ordinary_buffer_end (x z:S) args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
Qz1d0.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros Mx (J & Buf & Cell) Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1(proj1(proj1 J)))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(rj_window_write x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(buffer_fields_transfer x z ev _ _ Buf).
+ now rewrite G.
+ intros i I;unfold gas_cell;apply High;unfold buffer_offset in I.
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx
(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz))) Cell).
Qed.

Lemma ordinary_copy_end (x z:S) r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H (I & Fp & K);pose proof(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(rj_inv_data h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(buffer_data_transfer s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms
(conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal (fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It))) K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u /\P u /\memory_globals y=memory_globals u /\memaddrs y=memaddrs u /\be y=be u).
assert(Shift:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0 (w & Mw & Pw & Ew & Dw & Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u (w & Mw & Pw & Ew & Dw & Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I & Fp & K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(mapped_preserved _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->launch_flow r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(checked_effects_sound copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl))))) E Flow). }
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I & Buf & K).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(checked_stack_keep y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(buffered_phrase copy_pc y z ev rec 3 r CheckPC My Fr (conj(proj1(proj1(proj1 I)))Buf) R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qz35f1.

Module Qz35f2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1d87 Qz1d9c Qz1d9d Qz20db Qz20e0 Qz20e1 Qz1d9f Qz2265 Qzd77 Qz12c Qzd Qzb Qz1cc8 Qze93 Qzfaa Qz1d91 Qz45e Qz96 Qzfc5 Qz26 Qz483 Qz1c07 Qz1cb5 Qz1f41 Qz2ef3 Qz1e Qz95b Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qza1 Qz33ed Qz33f0 Qz33f1 Qz33ef Qz2e8e Qz822 Qz1e3 Qzf Qz15 Qz11ad Qza01 Qz1e2 Qzaf Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz3533 Qz3534 Qz3535 Qzf0e Qzd77.
Import Qz3536 Qz1d91 Qz190f Qze13 Qza01.
Import Qz3206.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.

Import Qz34c6 Qz1ccf Qz3bb Qz258 Qzd80 Qzd7d Qz1847 Qz18d5 Qz45e Qz26 Qzd.
Import Qz3537 Qz3532 Qz20da.
Import Qz35e8 Qz35ee Qz359e Qz35ef Qz35f0 Qz35f1.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.



Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->

fb=function_body guestFn_op_extcodecopy ->copy_ready h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->finish_or_error r ->lower<=clock z0 ->
let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\G h) ->Ready z0 /\G z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early (out & Init & Path) Room Sub -> Copy Buf Bh Run Good Low G Rh.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=function_body guestFn_op_extcodecopy)in *.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).

destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k copy_after_warm h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & WatchX & Addr & Rx & F)].
{ exact(proj2 Done). }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz15.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D CodeSite U P ltac:(lia) Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia) Sponge Fr Gap Q RM Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as((_ & Bz) & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(Code:writer_seen fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply HighZ.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }

pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:under_output start (function_body guestFn_ext_code_of) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia) Ben Kaddr Body (proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P ltac:(lia) Nib Sp Pl Early Kaddr Hi Fit Body
(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ (proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(copy_ready_span h ev rec Mh Fr Gap (proj1(proj1(proj1(proj2 Bh)))) Buf Copy h eq_refl
(seen_journal_cells h ev (proj1 Mh) Warm Code) u Next site args w Here AtCall Bw). }

destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(rj_frame z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_ & _ & Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0 (eq_trans F Ft) Field).
Qed.
End Account.
End Qz35f2.

Module Qz35f3.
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
Import Qz48f Qzeec Qz505 Qz2266 Qz1d9b Qz1f2d Qz1db0 Qz1db3 Qz1db2 Qz12c Qzd Qzb Qz2e78 Qz2e8 Qz362 Qz13eb Qz13e3 Qz171b Qz170c Qz1716 Qz200 Qz96 Qz136 Qz1ccc Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz483 Qz1c07 Qz1033 Qz2e8c Qz1e Qze13 Qz1bf6 Qzfa Qz2ef Qzeb Qz1d0 Qzf2c Qza0 Qza1 Qz2e8d Qz1248 Qz1930 Qzf Qz1ced Qz1029 Qz15 Qz6f Qz1b2b Qza01 Qz84f Qzee5 Qz9b.
Import Qz2e8e Qz2e90 Qzd81.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import Qz18b7 Qz257 Qz19b5 Qz280 Qz2d0 Qzd9f Qz1e Qz2c4 Qzeb Qz1928 Qza0 Qz2ea6 Qz1a8b Qz13fd Qz19b1 Qz18bb Qz18c0 Qz2de Qzf Qz6f Qz1a0 Qzdfe Qz18b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1993 Qzf58 Qz2df Qz70 Qz207 Qz482 Qz203 Qz47f Qz8a Qzf0e Qz1e3 Qz1dd Qza0 Qz9b Qz136 Qz6f Qzeb.
Import Qz2ea5.
Import HostMemory.
Import Qz35bd Qz3595 Qz359e Qz1cd1 Qz35a4.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35c9 Qz95b.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

(* Both exits of a routed opcode keep the cache. The error handler
   writes scratch words, disjoint from the heap even after growth. *)
Lemma ordinary_routed_cache (a out:S) ev rec op name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall h y r,reached frame_dispatch_call a body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
lower<=clock y ->G h ->startup_stack y ev rec /\G y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)(reached_root _ _) Fetch Call)as Dispatch.
set(P:=fun x:S=>startup_stack x ev rec /\G x).
assert(Pcl:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x y SF (St & R);split;[change(startup_stack(state_frame y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen frame_dispatch_call a en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl (N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(move z (set_locals(locals a)z) eq_refl (proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Rz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 Rz))as(hp & os & fs & warm & Ptr & _).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room entry u hp Mz Ptr Dom Byte _ _ (move z entry eq_refl Rz)).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry) (proj1 Mz) eq_refl _ _ Exec).
+ split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End Qz35f3.

Module Qz35f4.
Import Qz18b7.
Import Qzd Qz12c Qzb.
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
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Import Qz35e7 Qz35c9 Qz35eb Qz359e Qz35bd Qz196e.
Section Self.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\caller_table_links s.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem ordinary_selfbalance_handler input ctxt s0 k lower (h t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
under_output start (function_body guestFn_op_selfbalance) h ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+59<=w2n tx ->
executing_stack_state h ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
let CacheLive:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(caller_table_links h /\CacheLive h) ->evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
executing_stack_state t ev rec /\(caller_table_links t /\CacheLive t).
Proof.
intros D start builder U P (out & Init & Path) Nib SpongePl Pl (BL & LB & BA & AT & AF) GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & CapEnd & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }

refine(selfbalance_fee_body _ h h t ev cm target r
(fun x=>executing_stack_state x ev rec /\(caller_table_links x /\CacheLive x)) (reached_root _ _) Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q))) _ _ _ (conj St Rh) Body Good).
- intros x y Eq (Stx & Rx);split.
+ change(executing_stack_state(state_frame y)ev rec);now rewrite Eq.
+ split.
* exact(Qz18b7.caller_table_links_frame x y Eq (proj1 Rx)).
* exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq (proj2 Rx)).
- intros stmt x y o fuel Check Mx (Stx & Rx) Step Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr (proj1 Stx) Step Flow)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & _ & Bt & _).
split.
+ assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(below_slot x ev rec _ Fr Gap Stx L)as(Clear & _ & Cell).
exact(proj1(phrase_cell stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+ pose proof(proj1(proj1(proj2 Rx)))as(hp & os & fs & wm & H & _ & Max & _).
assert(K:forall i,List.In i catalog_opcode_keys ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
* refine(proj2(payment_below_heap bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H K _ (conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
* refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Own Room x y hp Mx H Dom Bt (stack_phrase_ws stmt x y fuel o Check Mx Step Flow) _ (proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1 St)) Fr Fee Eq)as Outer.
pose proof Outer as(Dom & B & Keys & Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first (proj1 Ix) Outer))as Pass.
pose proof(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as Query.
assert(Phase:readable_phase true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1 Q))as(sp & Sp & SpBound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(readable_account_high input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Get _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(executing_stack_high_keys en z ev rec Fr Gap Gk High (proj1 Q))as Stack.

split;[exact Stack|].
assert(O:under_output start (function_body guestFn_get_account) en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia) ltac:(lia) O Hit Get ltac:(lia) Room Cover Arg GapKey ltac:(lia)
(readable_key_regions bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qz35f4.

Module Qz35f5.
Import Qz35ee Qz1518.
Import Qz3536 Qz1d91 Qz190f Qze13 Qza01.
Import Qz3206.
Import Qza1 Qze74 Qz13fc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qzeec Qz1d87 Qz21dd Qz21df Qz1d8c Qz1d93 Qz1d8a Qz1d8d Qzd77 Qze14 Qzb Qz1cc8 Qze93 Qz45f Qz45e Qz96 Qz136 Qz953 Qz26 Qz120e Qz11a8 Qz483 Qz487 Qz1cb5 Qzf38 Qz1e Qz95b Qz13b8 Qzeeb Qz2ef Qz7ca Qzf0e Qz1d0 Qz1170 Qza0 Qz33e9 Qz33ec Qz1e3 Qzf20 Qzf Qz1d85 Qz15 Qz13fe Qz1ccd Qz9b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import Qz2ea6 Qz3302 Qz34ba Qz18bb Qz18b3 Qz13fd Qz819 Qz1a0.

Import Qz34c6 Qz1ccf Qz3bb Qz258 Qzd80 Qzd7d Qz1847 Qz18d5 Qz45e Qz26 Qzd.
Import Qz3537 Qz3532 Qz20da.
Import Qz35e8 Qz35eb Qz359e.
Section Account.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links s /\covered_reads dir (w2n arr+128) (w2n tx) owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s /\startup_stack s ev rec.


Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
under_output start fb h ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(fb=function_body guestFn_op_balance \/fb=function_body guestFn_op_extcodehash \/fb=function_body guestFn_op_extcodesize) ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->finish_or_error r ->lower<=clock z ->
let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h /\Live h) ->Ready z /\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early (out & Init & In) Room Sub Kind Bh Run Good Time Live Rh.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL & LB & BA & AT & AF).
assert(Core:forall en t v a b,
reached fb h (function_body guestFn_get_account) en ->
reached Qz15.entry_call start (function_body guestFn_get_account) en ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),t) ->
(Ready en /\Live en) ->Ready t /\Live t).
{ intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_get_account) en)
by exact(ex_intro _ out(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(ready_balance_getter bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia) ltac:(lia) ltac:(lia) Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _
D U P Nib Sponge Pl ltac:(lia) ltac:(lia) Origin Root Body Low Room Sub Key ltac:(lia) ltac:(lia)
(or_introl(or_intror(conj Hi Fit))) Ix (proj1(proj2(proj1 Re))) Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ bal_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_balance_shape (proj1 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ Qz1d87.hash_tail bal_charge false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape (proj2 account_tails_checked) account_charge_checked Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ size_tail size_charge true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape (proj1 size_checks) (proj2 size_checks) Visit B T Fn Rh Bh ltac:(lia) U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body (Re & Ce).
assert(Origin:under_output start (function_body guestFn_ext_code_of) en)
by exact(ex_intro _ out(conj Init(Qz1e3.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
split.
+ exact(ready_external_lookup bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+ pose proof Inv as(N & Ien & _ & Ix & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body (conj(proj1(proj2(proj1 Re))) Ce))).
Qed.
End Account.
End Qz35f5.

Module Qz35f6.
Import Qz35f2 BBCopy Qzfc5 Qz1518 Qze13.
Import Qzd9f.
Import Qz18b7.
Import Qzd Qz12c Qzb.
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
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Import Qz35e7 Qz35c9 Qz35eb Qz359e Qz35bd Qz196e.

Import Qz1f71 Qz13b8 Qz35f3 Qz35f4 Qz307e Qz1ced.


Import Qz1d87 Qz35f5 Qz3302.

Definition ordinary_balance_entry (pre:S) bs pl rows n bo arr tx log buf dir msg fence first owns :=
caller_table_links pre /\covered_reads dir (w2n arr+128) (w2n tx) owns pre /\
exists root stack ev rec tail l aa ak,
bal_inv pre root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak pre.

Theorem ordinary_balance_dispatch input ctxt s0 k lower (pre a b:S) op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->
banked_buffer_head start pre ->(op=60 ->copy_ready a) ->
(op=60 \/(op=49 \/op=63 \/op=59)) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room Equal
(Links & Covered & root & stack & ev & rec & tail & l & aa & ak & Inv) Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest & ( (X & _) & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op simple_ops)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec op _ _ (simple_route op Simple)(simple_fn op Simple) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(bal_inv_frame pre pre h root stack ev rec tail l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first aa ak E Inv)
as(N & (Xh & Res & _) & Handles).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(covered_same dir (w2n arr+128) (w2n tx) owns pre h E Covered)as C.
pose proof Bounds as(_ & _ & BA & _).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e & d & rest & rt & st & ((Act & _) & _) & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 X))as Act0;unfold active_child in Act,Act0;rewrite Act0 in Act;injection Act as <-.
assert(Bf:placed_frame_buffer h ev)by(change(placed_frame_buffer(state_frame h)ev);now rewrite E).
assert(Cp:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Frame.
apply(Copy eq_refl);change(active_child(state_frame h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp & os & fs & wm & Ptr & _ & Max & BT & TF & FM & MF & Fh & _).
pose proof Bounds as(_ & _ & _ & AT & _).
assert(Order:storage_key_order bs tx)by(split;[apply block_key_above_record|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base eq_refl Cp Bf
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post). }
assert(Kind:function_body(simple_decl op)=function_body guestFn_op_balance \/function_body(simple_decl op)=function_body guestFn_op_extcodehash \/function_body(simple_decl op)=function_body guestFn_op_extcodesize)
by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia)
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Room Base Kind
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles)) Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh))) Gh))as((_ & Stack) & Post).
exact(conj Stack Post).
Qed.
End Qz35f6.

Module Qz35f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1a70 Qz190f Qz207 Qzfc5 Qz13d6 Qz2c4 Qz13b8 Qz1d0 Qzf2c Qza0 Qz30e1 Qz31ff Qz1b21 Qzd81 Qzf.
Import Qz3245 Qz3052 Qz304b Qz3050 Qz2ea4 Qz307e Qz18b3 Qz2ef2 Qza01 Qz2448 Qz45e Qzf20 Qz7ca.
Open Scope N_scope.

Import HostMemory.
Import Qz35f6 Qzd9f Qz3217 Qz3302 Qz2ec5 Qz2ec8 Qz36a Qzf58.
Local Opaque evaluate guest_table guestAst.

(* Recover both account entry conditions from the existing packet and
   journal histories, without assuming facts at any handler return. *)
Lemma ordinary_account_entries (start head pre:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf dir msg fence first owns (Live:state 64 HostMemory.HostMemory->Prop):
Qzf58.driver_prefix head pre ->Live pre ->
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
receipt_root_query head msg owns ->
runtime_tables_owning pre bs tx msg fence first owns ->
covered_reads dir (w2n arr+128) (w2n tx) owns pre ->
(caller_table_links pre /\forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) /\
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere (((ev & rec & tail & root & stack & X & Nest & Spill & _) & Keys) &
(Full & Pack & Owned & _) & Targets & Journal) Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_ & _ & _ & _ & (e & r & aa & ak & _ & _ & _ & Links) & Core & Caller & _).
pose proof Links as((EvA & CurA & _) & T & _).
pose proof(proj1 X)as(Ev & Cur & _).
unfold active_child in EvA,Ev;rewrite Ev in EvA;injection EvA as <-.
rewrite Cur in CurA;injection CurA as <-.
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold active_child in H;rewrite Ev in H;injection H as <-.
destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
+ exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
+ exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail (proj1 Targets) Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl)))
(conj Links(handles_from_core pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End Qz35f7.

Module Qz35f8.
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
Import Qz21dd Qz1cd5 Qz1f5c Qz21cc Qzd77 Qz1a9c Qz1f6e Qza0 Qz2e75 Qz30e3 Qz30e2 Qz31cb Qz1ba7 Qz1a0.
Open Scope N_scope.


Import Qz31cc Qz30e8 Qz3595 Qz3591 Qz1f0b Qz1a70 Qzf20 Qza12 Qz819 Qza01 Qzd6c Qz18d2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The cache can move during SLOAD or SSTORE. Preserve the two intervals
   that matter at return and join the new arrays with the old packet. *)
Lemma ordinary_cache_motion (start s t:S) bs pl rows n bo arr tx log buf msg fence first packet frames:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start s bs arr tx msg fence first packet ->
preserves_regions s t bs tx msg fence first ->
cache_motion s t ->
storage_head bs pl rows n bo arr tx log buf msg fence first t frames ->
creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws
(world & item & owns & bytes & Fence & _ & Owned & Size & Work & _ & Live & Gap & Old & Group)
Pass Motion ((w & next & Loc & Place & New & NewGroup) & Journal & _).
pose proof Live as(_ & _ & _ & _ & _ & Name & _).
pose proof New as(_ & _ & _ & _ & _ & Name' & _).
rewrite Ws,Name in Name';injection Name' as <-.
split.
{ exists world,next; exact(conj Loc(conj Place(conj New(conj (Journal _ _ New) NewGroup)))). }
pose proof Group as(hp & _ & _ & _ & H & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more & T & Incl).
pose proof(join_reservations t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/cache_ownership world next bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k),bytes.
refine(conj (or_introl(Incl _ _ Fence)) (conj _ (conj (or_introl(Incl _ _ Owned)) (conj Size
(conj Work(conj Place(conj New(conj _ (conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- intros b len Seg.
assert(C:forall c k,instance_segments item c k ->segment_apart bs (w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold segment_apart;lia. }
pose proof(Motion bs (w2n arr+128-w2n bs) Low ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo & _ & Phi).
assert(C:forall c k,instance_segments item c k ->segment_apart packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold segment_apart in *;lia. }
pose proof(Motion packet 96 Plo ltac:(lia) ltac:(lia) C b len Seg)as Apart.
unfold segment_apart in *;lia.
Qed.
End Qz35f8.

Module Qz35f9.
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
Import Qz21dd Qz1cd5 Qz1f5c Qz21cc Qzd77 Qz1a9c Qz1f6e Qza0 Qz2e75 Qz30e3 Qz30e2 Qz31cb Qz1ba7 Qz1a0.
Open Scope N_scope.


Import Qz31cc Qz30e8 Qz3595 Qz3591 Qz1f0b Qz1a70 Qzf20 Qza12 Qz819 Qza01 Qzd6c Qz18d2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3280 Qz31cd Qz30e6 Qz265b.
Lemma ordinary_pin_return (start a b:S) bs pl rows n bo arr tx log buf msg fence first packet:
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first ->
preserves_regions a b bs tx msg fence first ->
creation_cache a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
creation_cache b bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros (ws & kb & X & Bundle & Keep) Pass
(world & item & Loc & _ & Live & Journal & Group)
(u & q & owns & bytes & Fence & Gap & Owned & Size & Work & _ & L & Clear & Other & Tables).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp & Pin).
pose proof(proj2(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(unpin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b (Keep stamp Pin))
as((_ & next & addr & rows0 & (Place & Prefix) & _) & New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws (fst stamp) u q At L)as(-> & ->).
destruct(Pass _ Group)as(more & T & Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal
(runtime_subset b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide & R & Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other
(runtime_subset b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End Qz35f9.

Module Qz35fa.
Import Qz2eee Qz327e Qz2ec3 Qz2f3e.
Import Qz3529.
Import Qz352a.
Import Qz352b Qz490.
Import Qz352c Qz2eec Qz1c59 Qz20d3.
Import Qz352d.
Import Qz30e2 Qz3530 Qz3300.
Import Qz2ef2 Qz3531 Qz304b Qz2448 Qz81c.
Import Qz3538 Qzfc5.
Import Qz1518 Qze13.
Import Qz483.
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
Import HostMemory.
Import Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz353f Qz3540 Qz3206 Qz1d87 Qz1847 Qz45e Qzf38.
Import Qz3302.
Import Qz353c Qz353e Qz7cd Qz45f Qz7ca.
Import Qzd7d Qz1e3.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e78 Qz1bc3 Qz1bc4 Qz353a Qz353b Qz3539 Qz1716 Qz31d2 Qz15 Qz136 Qza01 Qzd6c Qza0 Qz12dc.
Import SourceSemantics.

Import Qz35f8 Qz1ae5 Qz13eb Qz1a70 Qz36a Qz13e3 Qz359e Qz35bd Qz3248 Qz3243 Qz31fa Qz323d Qz3266 Qz3265 Qz2e9a Qz1cd1 Qz257 Qz2ec5 Qz31cc Qz30e1 Qz31a2 Qz21dd Qz305f Qz1b21 Qz1ba7 Qz1b30 Qz207c Qz13b8 Qz3300 Qz30de Qz303f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz18c0 Qz3280 Qz35f9 Qz31d0 Qz274 Qz6f Qzeb Qz47f Qz203 Qzc4.
Definition ordinary_launch_path (head pre a b:S) lower:=
exists pc,let y:=leave_dispatch(dec_clock pre)b pc in
evaluate(frame_iteration,dec_clock pre)=(None,y) /\enters_loop frame_guard y=true /\
lower+1<=clock y /\a=frame_call_state(before_selection(dec_clock pre))pc /\
eval(dec_clock pre)(gas_load(strlit "ev")0)=Some pc /\
forall j,~cleanup_step(dec_clock pre)y j.

Lemma ordinary_launch_pins input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf msg fence first owns (Live:S->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start driver head ->
unpaired_releases_from Qz15.entry_call start (lower+1) ->saved_pair_words Qz15.entry_call start (lower+1) ->
receipt_root_query head msg owns ->
launch_storage_ready start (lower+1) ->
(forall p len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first p len ->owns p len) ->
Qzf58.driver_prefix head pre ->enters_loop frame_guard pre=true ->
ordinary_launch_path head pre a b lower ->
Live pre ->payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
storage_chains bs pl rows n bo arr tx log buf msg fence first pre ->
reached Qz15.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
~priced_stack_at a op ->List.In(w2n op)packet_writers ->List.In(w2n op)launch_bytes ->
runtime_tables_owning pre bs tx msg fence first owns ->
runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On (pc & Iter & Again & High & -> & Pc & NC)
AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=leave_dispatch(dec_clock pre)b pc)in *.
destruct(source_work_total statement_steps frame_iteration(dec_clock pre))as(j & W).
set(R:=fun x:S=>runtime_tables_owning x bs tx msg fence first owns /\caller_table_links x).
assert(Tables:forall x,R x ->runtime_tables_owning x bs tx msg fence first owns /\
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\caller_table_links x).
{ intros x (T & L);exact(conj T(conj(runtime_subset x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank & Packet & Targets & Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_ & _ & _ & _ & _ & _ & Caller & _).
assert(Old:protected_driver start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F & B & O & Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:payment_active_head start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj (preserve_reservations_frame b y bs tx msg fence first eq_refl owns Post)
(caller_table_links_frame b y eq_refl Links))).
exact(proj2(proj2(dispatch_launch_motion input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R
D Init U P Query Tables Launch pre y j Prefix On Iter Again High W (conj Pre Caller) Final Old H
pc b op (NC j) Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End Qz35fa.

Module Qz35fb.
Import Qz35f9 Qz3280.
Import Qz2eee Qz327e Qz2ec3 Qz2f3e.
Import Qz3529.
Import Qz352a.
Import Qz352b Qz490.
Import Qz352c Qz2eec Qz1c59 Qz20d3.
Import Qz352d.
Import Qz30e2 Qz3530 Qz3300.
Import Qz2ef2 Qz3531 Qz304b Qz2448 Qz81c.
Import Qz3538 Qzfc5.
Import Qz1518 Qze13.
Import Qz483.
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
Import HostMemory.
Import Qz18b7 Qz20af Qz20b0 Qzd77 Qzb Qz190f Qz14fd Qz13e3 Qz1b30 Qz200 Qz206 Qz207 Qz36a Qzd9f Qz1923 Qz70 Qz2c4 Qz13b8 Qz2ec8 Qz1928 Qz1c4a Qzf0e Qz1d0 Qza0 Qza1 Qz33f3 Qz2b8d Qz33eb Qz2ea6 Qz3217 Qz2ea5 Qz2ec5 Qz18bb Qz18c0 Qzf Qz819 Qza12 Qz15 Qz352 Qz1a0 Qz18b3 Qz9b.
Import Qz1bc3 Qza01.
Import Qz3043 BBCopy Qzfc5.
Import Qz33f6 Qz3300 Qz30e2.
Import Qz3401 Qz2e9a Qz2448 Qz304b Qz3050 Qz3052 Qzd80 Qzf20 Qzd6c Qz307e Qz31d2 Qz26.
Import Qz3402 Qz47d Qz47c Qz474 Qz2ef Qz1e.
Import Qz136 Qz33c8 Qz3020.
Import Qz353f Qz3540 Qz3206 Qz1d87 Qz1847 Qz45e Qzf38.
Import Qz3302.
Import Qz353c Qz353e Qz7cd Qz45f Qz7ca.
Import Qzd7d Qz1e3.
Import Qz3539 Qz338d Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e78 Qz1bc3 Qz1bc4 Qz353a Qz353b Qz3539 Qz1716 Qz31d2 Qz15 Qz136 Qza01 Qzd6c Qza0 Qz12dc.
Import SourceSemantics.

Import Qz35f8 Qz1ae5 Qz13eb Qz1a70 Qz36a Qz13e3 Qz359e Qz35bd Qz3248 Qz3243 Qz31fa Qz323d Qz3266 Qz3265 Qz2e9a Qz1cd1 Qz257 Qz2ec5 Qz31cc Qz30e1 Qz31a2 Qz21dd Qz305f Qz1b21 Qz1ba7 Qz1b30 Qz207c Qz13b8 Qz3300 Qz30de Qz303f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ordinary_storage_entry (start head pre:S) bs pl rows n bo arr tx log buf dir msg fence first
(owns:word 64->N->Prop) (Live:S->Prop):=
payment_active_head start head bs pl rows n bo arr tx log buf msg fence first Live pre /\
storage_chains bs pl rows n bo arr tx log buf msg fence first pre /\
receipt_root_query head msg owns /\
exists sel,covered_reads dir (w2n arr+128) (w2n tx) sel pre /\
cache_clear_of sel pre /\forall p len,sel p len ->owns p len.

Theorem ordinary_storage_dispatch input ctxt s0 k lower (head pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
under_output start frame_dispatch_call a ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Qzf58.driver_prefix head pre ->enters_loop frame_guard pre=true ->lower+1<=clock pre ->
state_frame a=state_frame pre ->driver_stack_placed a ->
((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)launch_bytes) ->
(List.In(w2n op)launch_bytes ->runtime_tables_owning b bs tx msg fence first owns ->caller_table_links b ->
launch_preserves_pins a b bs pl rows n bo arr tx log buf msg fence first) ->
(w2n op=85 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->store_memory lower a ev rec) ->
(w2n op=255 ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->destruct_fields a ev rec) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G
(Heads & Storage & Query & sel & ReadSel & Clear & Pick) Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre (eq_sym Eq) Live)as Pre.
pose proof Heads as(((ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _) & Keys) & (Full & Pack & Owned & Order0) & (Targets & _) & Journal).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Space & _) & _).
assert(Entry:executing_stack_state a ev rec)by(change(executing_stack_state(state_frame a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables & Sponge & Bl & End & Warm & Core & Caller & Jname & Jcap).
pose proof Warm as(e & r & aa & ak & _ & _ & _ & Links).
pose proof Links as((EvA & _) & T & _).
pose proof(proj1(proj1 Entry))as Active.
unfold active_child in EvA,Active;rewrite Active in EvA;injection EvA as <-.
pose proof(proj1 X)as(Ev & Cur & _).
assert(Chain:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Xi) & _).
pose proof(xinv_data pre a root stack ev rec tail l Nest (f_equal(@memory_globals _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(reserved_chain_mg pre a bs tx msg fence first _ (f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:receipt_readable_target bs tx msg fence first pre ev).
{ destruct(classic(saved_target pre ev rec tail))as[Saved|Fresh].
- exact(saved_target_readable pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(receipt_origin_readable head pre bs tx msg fence first ev owns Query Rt
(target_from_stack head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first pre a _ Eq (Storage ev rec tail Chain))as Old.
assert(BufA:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Eq).
pose proof(executing_stack_floor pre ev rec X)as Small.
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Pack Owned) ev rec tail Chain ev rec (or_introl eq_refl))as Log.
assert(Ca:current_chain a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0 & Cur0 & _).
exact(conj Ev0(conj Cur0(spill_chain_memory pre a ev rec _ (f_equal(@memory 64 _)Eq) Spill))). }
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:storage_key_order bs tx).
{ pose proof T as(ptr & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & SizeM & First & _).
split;[apply block_key_above_record|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
payment_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold launch_bytes in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(registered_creation_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create")=function_body(opcode_decl 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_create2")=function_body(opcode_decl 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_paid_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA (readable_target_frame bs tx msg fence first pre a ev Eq Target) Paid Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Paid as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_call")=function_body(opcode_decl 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_callcode")=function_body(opcode_decl 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(registered_quiet_dispatch (w2n op) input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space (proj2 Links) U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold payment_handler.
destruct Quiet as[Q|Q];rewrite Q in Handler |- *;cbn[writer_callee];cbv zeta.
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_delegatecall")=function_body(opcode_decl 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz (Reg & _).
assert(Name:ep_bodyof(strlit "op_staticcall")=function_body(opcode_decl 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a frame_opcode_fetch=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold payment_handler;rewrite IsSload;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sload")=function_body guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_load_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space (proj2 Links) U P Time BufA Old
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
call z res At eq_refl Run Good Reg)as(St & Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a frame_opcode_fetch=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold payment_handler;rewrite IsStore;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_sstore")=function_body guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_store_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail) ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a frame_opcode_fetch=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold payment_handler;rewrite IsDestruct;cbn[writer_callee];cbv zeta.
intros ls rt res z Enter At Run Good Tz (Reg & _).
pose (call:=set_locals ls(dec_clock(dispatch_entry a(w2w op)))).
assert(Name:ep_bodyof(strlit "op_selfdestruct")=function_body guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(registered_destruct_dispatch input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch255 E Xa Fr Space (proj2 Links) U P
Caller (readable_target_frame bs tx msg fence first pre a ev Eq Target) Time Bl Gap End Old
Ca Nest Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(packet_stack_frame pre a msg Eq Pack)(packet_owner_frame pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) Room Bounds
(cache_clear_frame sel pre a Eq Clear) (covered_same _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
call z res At eq_refl Run Good Reg)as(Rz & St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\caller_table_links b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer (Handler wide Incl))as Leaf.
exact(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma (Incl _ _ (Base _ _ (or_intror(conj eq_refl eq_refl)))) Room Leaf E Time
(conj(conj(conj T0(proj2(proj1 Live))) Caller) Stack))). }
assert(Move:preserves_regions a b bs tx msg fence first).
{ intros Q T0;pose proof(join_reservations a bs tx msg fence first owns Q (proj1(proj1 Live)) T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _ (fun _ _ H=>or_introl H) Both)))|intros;now right]. }
destruct(Transfer owns (fun _ _ H=>H)(proj1(proj1 Live)))as(Reg & Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet
(Launch Start (proj1 Reg) Linked) Move (proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:storage_head bs pl rows n bo arr tx log buf msg fence first b ((ev,rec)::tail) /\cache_motion a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->lower<=clock x ->
steady_live start head bs pl rows n bo arr tx log buf msg fence first G x ->
forall z,state_frame z=state_frame x ->
active_warm_driver bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z).
{ intros x Past _ _ ((Lx & (_ & _ & _ & J) & _) & _) z F.
destruct(J Past Lx z F)as(_ & _ & _ & _ & Act & _);exact Act. }
pose proof(packet_load_step input ctxt s0 k head lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(steady_live start head bs pl rows n bo arr tx log buf msg fence first G) D U P ActiveAt
(steady_load start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets)) a b op Eq Site Fetch E Time Move
ltac:(rewrite IsRead;cbn;intuition discriminate) root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_ & Obs & Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(load_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(store_storage_packets input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_ & Obs & Keep).
exact(store_storage_head input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old
(stationary_back a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site Handles)as Layout.
pose proof T as(hp & _ & _ & _ & Ptr & _).
destruct(destruct_storage_head input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E Time Layout (proj2(proj2(proj2 Links))) (readable_target_frame bs tx msg fence first pre a ev Eq Target)
Jname (Fields Destruct ev rec Entry Fr Space) Bl End Ca Nest Xa Ptr BufA Res (reserved_log_transfer pre a bs tx msg fence first ev Eq Log)
(receipt_order_frame pre a Eq Order0)(packet_stack_frame pre a msg Eq Pack)
(packet_owner_frame pre a bs tx msg fence first Eq Owned) Move Old)as(_ & Post & Motion).
exact(conj Post Motion). }
pose proof Bounds as(_ & LB & BA & AT & _).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet ((ev,rec)::tail)
ltac:(lia) ltac:(lia) AT Room (run_keeps_key _ _ (proj1 ws_pointer_after_init)(frame_dispatch_call,a)(proj1 Ma)eq_refl _ _ E)
(proj2(proj2 Live)) Move (proj2 Post)(proj1 Post)).
Qed.
End Qz35fb.

Module Qz35fc.
Import Qz21cc Qz20af Qz1928 Qz1cde Qz1cd5 Qz18b7.
Import Qz1e3.
Import Qz13eb.
Import Qzb.
Import Qzd Qz1b20 Qz96.
Import Qzf20.
Import Qz2ec3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2faa BBCopy Qz20cb Qz20ce Qz20d3 Qz239b Qz1a70 Qz1f6b Qz12c Qz13e7 Qz1b30 Qzda6 Qz200 Qz36a Qzfc5 Qz1e Qz13b8 Qz2ef Qz1c59 Qz1c5b Qz1d0 Qza0 Qza1 Qz30de Qz2ec4 Qz2eec Qz2ec5 Qz2ec2 Qz1ba7 Qz1b21 Qzf Qz15 Qz1a0 Qzaf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz1f75 Qz20d3 Qz1f71 Qz12dc Qz13e3 Qz136 Qzd9f Qz2b8d Qz3306 Qz353d Qz3539 Qzfa.
Import lemmas.
Import asm.
Import list.
Import extra.


Import Qz353e Qz303f Qz359e Qz30e2 Qz323e Qz2e75 Qz30e8 Qz1f0b Qz1cdf Qz1f58 Qz1f5c Qz265b Qz3595 Qz2ea6 Qz18bb Qzd81 Qzd77 Qza01 Qzd80 Qz819 Qz1a0 Qz9b Qz35e2 Qz1a8a Qz18b3.
Import ListNotations.

Definition ordinary_log_entry (start pre:S)bs tx msg fence first dir:=
caller_table_links pre /\packet_full_head start pre /\receipt_packet_stack pre msg /\
packet_owner pre bs tx msg fence first /\guest_arenas pre /\
history_read_limit pre dir (w2n tx) /\
forall ev rec tail,current_chain pre ev rec tail ->packet_cache_gap msg pre ((ev,rec)::tail).

Theorem ordinary_log_dispatch (start pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) (op:word 8) lower:
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
List.In(w2n op)log_bytes ->state_frame a=state_frame pre ->
banked_buffer_head start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->
copy_ready a ->driver_stack_placed a ->
owns packet (w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(block_key_address bs) ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros M Site In Same Bank (Links & Full & Floor & Own & Arena & Limit & Gap) Copy Stack Owned Room Bound Fetch Call Cut G
(Reg & (world & item & Loc & Placed & Cache & Journal & Group) &
(u & q & more & bytes & Region & MsgGap & Packet & Size & Work & Place & L & Away & Clear & Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)packet_writers)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->
runtime_tables_owning a bs tx msg fence first wide ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(packet_log_handler start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide op lower
M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(payment_selected_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) wide a b op lower
Fetch Ma P Room Leaf Call Cut (conj(conj(conj T(proj2 Reg))(caller_table_links_frame pre a Same Links)) Stack)))). }
assert(Move:forall X,runtime_tables_owning a bs tx msg fence first X ->runtime_tables_owning b bs tx msg fence first X).
{ intros X T;pose proof(join_reservations a bs tx msg fence first owns X (proj1 Reg) T)as Both.
exact(runtime_subset b bs tx msg fence first X _ (proj1(Transfer _ (or_introl Owned) Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:cache_key_apart world item bs /\w2n world+40<=w2n bs).
{ pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Fit & _).
pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc p len Seg)as([Low|High] & _);lia. }
destruct Key as(Apart & Small).
assert(Prefix:cache_prefix a world item (block_key_address bs) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
{ refine(cache_owned_return a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold segment_apart in *;lia. }
destruct Bank as(ev & rec & tail & root & stack & X & Nest & Spill & _ & _ & Buf & _).
assert(Chain:current_chain pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & Inv) & _).
pose proof(proj2(packet_owner_reserved start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec (or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l (state_frame a));now rewrite Same).
assert(Ba:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);now rewrite Same).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));now rewrite Same).
assert(Ga:packet_cache_gap msg a ((ev,rec)::tail)).
{ change(packet_cache_gap msg (state_frame a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(receipt_log_cache start a b root stack ev rec tail l (w2n op) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first world item (block_key_address bs)
M Site Range Fetch Nest Ia Ba Aa Copy (reserved_log_transfer pre a bs tx msg fence first ev Same Res) Ga Small Loc Prefix Placed Call)as(Pl & Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End Qz35fc.

Module Qz35fd.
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
Import Qzd80 Qz12c Qzd Qz1c13 Qzb Qz96 Qzd6c Qzdee Qz1e Qz2ef Qz1d0 Qza0 Qz18b8 Qze00 Qzdf4 Qzf12 Qz17ba Qzd81 Qzf20 Qzf Qz819 Qza12 Qz848 Qz1a0 Qzd7b Qz89e Qz9b.
Import Qza01.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

(* Protect an owned cell on either side of the key workspace.
   The original ordinary_journal_word only covers cells above it. *)
Definition ordinary_journal_word {F}(s:state 64 F)bs tx (log:word 64) msg fence first addr:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\((w2n addr+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n addr) /\
~(w2n log<=w2n addr<w2n log+journal_bytes)) /\contained_word b len addr.

Lemma ordinary_packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp stop log ->
ordinary_journal_word s bs tx log msg fence first addr ->
ordinary_journal_word t bs tx log msg fence first addr /\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W (owns & b & len & Rt & O & L & Cell).
pose proof(combine_runtime_regions s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists (fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+ exact(reserved_tables_across_journal s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg) Bs Ts Dom Byte (fun a K A=>W a (or_introl K) A)).
+ exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h & _ & _ & _ & H & _ & _ & _ & Gap & Fm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold contained_word in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.

Lemma ordinary_packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
ordinary_journal_word s bs tx log msg fence first addr ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns & base & len & R & Own & Above & Cell) Member Field M T Body.
pose proof R as(hp & old & fresh & warm & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _ & Bounds).
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready & Apart).
destruct(Bounds _ _ Own)as(Lo & Size & End).
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma ordinary_packet_jset {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
ordinary_journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity) Domain Byte Frame Item)as(Next & Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory(state_frame t)addr=memory s addr);rewrite End.
exact(eq_trans (ordinary_packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) Keep).
Qed.

Lemma ordinary_packet_jdel {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
ordinary_journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & Stop & Al & Span & Bs & Ts & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(state_frame t)addr=memory s addr);rewrite End.
destruct(ordinary_packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next & Keep).
exact(eq_trans (ordinary_packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval)) Keep).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import Qzd80 Qze0e Qz2e9 Qz505 Qz2c1 Qz1a70 Qz1db1 Qz1cdb Qz1038 Qzd Qz1c13 Qz16f2 Qz1d8e Qz1b8 Qz170d Qz1709 Qz170b Qz1727 Qz170c Qz136 Qz1700 Qz169f Qzd6c Qz483 Qz1e Qze13 Qz959 Qzb0 Qz17aa Qz95a Qz165e Qz1257 Qz30f Qz1d0 Qza0 Qz2e80 Qzd81 Qzf20 Qzf Qz819 Qz13c1 Qz1029 Qza01 Qz84f Qz848 Qz1a0 Qzc7 Qz12ce Qz9b.
Import Qz1701.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1257.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1257.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1257.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma ordinary_packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
state_frame y=state_frame x ->ordinary_journal_word x bs tx log msg fence first addr ->ordinary_journal_word y bs tx log msg fence first addr.
Proof.
intros Eq (owns & b & n & R & Rest).
exists owns,b,n;exact(conj(preserve_reservations_frame x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem ordinary_owner_jcall_packet {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz1d0.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run Item.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1709.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(ordinary_packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run (ordinary_packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1709.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(ordinary_packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run (ordinary_packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem ordinary_transient_journal_packet {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz1d0.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(ordinary_owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition ordinary_journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
ordinary_journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma ordinary_transient_packet_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->ordinary_journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz1d0.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(ordinary_transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I Item).
Qed.

Theorem ordinary_transient_packet_word {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
ordinary_journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(ordinary_transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
destruct Item as(owns & base & len & Rt & O & High & Cell).
pose proof Rt as(hh & _ & _ & _ & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(E:hh=h)by(unfold heap_ptr_at in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold contained_word in Cell;lia. }
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz169f.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & Be2 & _).
pose proof(combine_runtime_regions e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/message_table_regions bs pl rows n bo arr tx log builder fence first p k).
assert(R2:runtime_tables_owning x2 bs tx msg fence first wide).
{ refine(owning_storage_key_frame e x2 bs tx msg fence first wide Both _ (proj1 Order)(proj2 Order) _ _ _ _).
- right;left;apply Qze0e.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:ordinary_journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(store_eval_frame _ _ _ _ E5)as(_ & G5 & _ & Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4' & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:runtime_tables_owning x5 bs tx msg fence first wide).
{ refine(reserved_tables_across_older_frame x2 x5 bs tx msg fence first h (heap_next h (n2w 32)) wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold heap_ptr_at;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold heap_next;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:ordinary_journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest Item5)(Keep a (Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem ordinary_tstore_site_packet {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz1d0.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
ordinary_journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13c1.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz169f.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(ordinary_transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run (ordinary_packet_word_frame y (set_locals ls(dec_clock y)) bs tx log msg fence first addr eq_refl Item)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd80 Qz1cef Qzd Qz1708 Qz170c Qz96 Qz136 Qz956 Qz1e Qz169d Qz30f Qz1d0 Qz2e80 Qz169b Qzf Qz1029 Qz1a0.
Import Qz1701.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem ordinary_tstore_packet_entry {F}(h y:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz1d0.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->ordinary_journal_word h bs tx log msg fence first addr ->
ordinary_journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit (owns & base & len & R & Item & Floor & Cell).
pose proof(proj1 M)as C;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->tstore_side ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _) Q;subst a;rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[function_body guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(C1':code x1=guest_table)by(rewrite C1;exact C).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=guest_table)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(pop_call x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=guest_table)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(charge_call x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(Cx4:code x4=guest_table)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(u256_call x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(Cx6:code x6=guest_table)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(arith_runtime2 h x7 bs tx msg fence first owns _ (w2n bs) R Tables Prefix (N.le_refl _) _ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top & _ & _ & _ & H & _ & Cap & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:tstore_side ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite (M6 a (proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a (Off 64 a ltac:(lia) Side)(Off 184 a ltac:(lia) Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia) Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia) Side)).
rewrite M1;reflexivity.
Qed.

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
Import Qzeec Qz505 Qz21dd Qz1d9b Qz1f2d Qz1db0 Qz1db3 Qz1db2 Qzd Qz2e78 Qz362 Qz13e7 Qz13eb Qz13e3 Qz1b30 Qz171b Qz170c Qz1716 Qz200 Qz136 Qz1ccc Qzfc5 Qz26 Qz1bc3 Qz1bc4 Qzd6c Qz483 Qz1c07 Qz1033 Qz1e Qze13 Qz13b8 Qz1bf6 Qzfa Qz1b17 Qz2ef Qz1d0 Qzf2c Qza1 Qz2e80 Qz31fc Qz2e8e Qz2e91 Qz31fd Qz31fe Qz1248 Qz1ba7 Qzd81 Qzf Qz819 Qz1029 Qz15 Qz1b2b Qza01 Qz84f Qz9b.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Theorem ordinary_transient_packet_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
w2n kb+32<=w2n addr ->kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
ordinary_journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Bounds:w2n kb+32<=w2n addr /\w2n addr+8<=scratchStart).
{ destruct Mode as(owns & base & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O & High & Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct Bounds as(AfterMsg & LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words addr (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(ordinary_tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(ordinary_tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End Qz35fd.

Module Qz35fe.
Import Qz35f2 BBCopy Qzfc5 Qz1518 Qze13.
Import Qzd9f.
Import Qz18b7.
Import Qzd Qz12c Qzb.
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
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Import Qz35e7 Qz35c9 Qz35eb Qz35bd Qz196e.

Import Qz1f71 Qz13b8 Qz35f3 Qz35f4 Qz307e Qz1ced.


Import Qz1d87 Qz35f5 Qz3302.


Import Qz35fd Qz353a Qz2e74 Qz35e2 Qz130e Qz257 Qz171b Qz1716 Qz1bc3 Qz1bc4 Qz2e78 Qz1a70 Qz1db2 Qzd81 Qz819 Qzd6c Qz18d2 Qz1cd1 Qz170c Qz1033 Qz1b2b Qz359e.
Import Parameters.

Theorem ordinary_tstore_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start frame_dispatch_call a ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n log ->creation_journal_names a log ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
state_frame a=state_frame pre ->caller_table_links pre ->banked_buffer_head start pre ->
eval a frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links (ev & rec & tail & root & stack & X & Nest & _) Fetch Call Cut G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(initialized_dispatch_key_bounds input ctxt s0 k a D Site)as(block & kb & Low & Al & B & Key & Hi).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k a _ _ D Site (reached_root _ _))as(bs0 & B & K0).
rewrite Bs in B;injection B as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 simple_ops)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 93 _ _ (simple_route 93 Simple)(simple_fn 93 Simple) Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick (Reg & Cold & Cache).
change(reached frame_dispatch_call a (function_body guestFn_op_tstore) h)in At.
change(evaluate(function_body guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof(executing_stack_data pre h ev rec (f_equal (@memory_globals _) E) X)as St.
assert(Gl:globals h=globals a)by exact(f_equal (@globals _ _) Frame).
assert(J:creation_journal_names h log)by(unfold creation_journal_names;rewrite Gl;exact Names).
rewrite <-Gl in Key,K0.
assert(Keep:forall more,runtime_tables_owning h bs tx msg fence first more ->
registered_heap y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\startup_stack y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(join_reservations h bs tx msg fence first owns more (proj1 Reg) T)as All.
destruct(registered_tstore bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Base p l Q)) Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order
(proj1 St)(conj(conj All(proj2 Reg)) L) Body Good)as(((Rw & Cat) & _) & End).
exact(conj(conj(runtime_subset y bs tx msg fence first more wide Rw(fun p l H=>or_intror H)) Cat) End). }
destruct(Keep owns (proj1 Reg))as(R & End);split;[exact End|split;[exact R|]].
assert(Msg:runtime_message_tables h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first)
by(exact(runtime_subset h bs tx msg fence first _ owns (proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(key_apart_actual h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL & LB & BA & AT & _).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->ordinary_journal_word h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more & p & len & (top & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound) & O & _ & Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold contained_word in Cell;lia. }
destruct(below_slot h ev rec addr Fr Gap St Small)as(Clear & _ & Live).
exact(proj2(proj2(ordinary_transient_packet_body h y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M0 Hit) Ready (proj1(proj1 St)) Fr Gap Key ltac:(lia) BL ltac:(lia)
(proj1 J)(proj2 J) K0 Order Floor St Body Good ltac:(lia) Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit)) eq_refl _ _ Body)
(fun more T=>proj1(proj1(Keep more T))) _ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(dispatch_witness_workspace input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+ apply Base;left;left;left;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz35fe.

Module Qz35ff.
Import Qzd9f.
Import Qz18b7.
Import Qzd Qz12c Qzb.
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
Import Qz2448 Qz249b Qz2f01 Qz13eb Qz13e3 Qz45e Qz200 Qz136 Qz1ccf Qz1ccc Qz26 Qz11a8 Qz1c07 Qz2ef2 Qz1e Qz95b Qzfa Qz2ef Qz2f2a Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza1 Qz33e9 Qz2e8e Qz2e91 Qz1e3 Qzf20 Qzf Qz819 Qz1d85 Qz2fab Qz15 Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz34c6 Qz34c7 Qz34c8 Qz3206 Qzd80 Qzd7d Qzd77 Qz18bb Qz18b3 Qz1847 Qz34bc Qz2ea6 Qz13fd Qz13fe Qza01 Qz265b Qzf0e Qz483 Qz190f Qza0 Qz13e3.

Import Qz35e7 Qz35c9 Qz35eb Qz359e Qz35bd Qz196e.

Import Qz1f71 Qz13b8 Qz35f3 Qz35f4 Qz307e Qz1ced.

Theorem ordinary_self_dispatch input ctxt s0 k lower (pre a b:S) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
under_output start frame_dispatch_call a ->mapped a ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->w2n(block_key_address bs)+64<=w2n bo ->
(forall p len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
banked_buffer_head start pre ->state_frame a=state_frame pre ->
caller_table_links pre ->(forall ev,active_child pre ev ->readable_target bs tx msg fence first pre ev) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
let G:=Qz359e.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P (out & Init & Reach) M Nib Sponge Pl Bounds Key Base Room
(ev & rec & tail & root & stack & X & Nest & _) Equal Links Target Fetch Call Time G Ga.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 71 _ _ (simple_route 71 (or_introl eq_refl))(simple_fn 71 (or_introl eq_refl)) Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:executing_stack_state h ev rec)by(change(executing_stack_state(state_frame h)ev rec);now rewrite E).
pose proof(caller_table_links_frame pre h E Links)as L.
pose proof Bounds as(_ & _ & BA & End & _).
assert(K:w2n(block_key_address bs)+59<=w2n tx)by lia.
pose proof(receipt_lookup_indexes h bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(runtime_subset h bs tx msg fence first _ owns (proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R))) L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room
input ctxt s0 k lower h y ev rec r D U P
(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At))) Nib Sponge Pl Bounds K St Fr Gap Ix
(readable_target_frame bs tx msg fence first pre h ev E (Target ev(proj1(proj1 X))))
(conj L Gh) Body Good Low)as(Stack & _ & Post).
exact(conj (proj1 Stack) Post).
Qed.
End Qz35ff.
