From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0002 ProofBatch0010 ProofBatch0004 ProofBatch0027 ProofBatch0039 ProofBatch0040 ProofBatch0012 ProofBatch0060 ProofBatch0062 ProofBatch0059 ProofBatch0133 ProofBatch0056 ProofBatch0051 ProofBatch0073 ProofBatch0057 ProofBatch0093 ProofBatch0065 ProofBatch0061 ProofBatch0074 ProofBatch0072 ProofBatch0131 ProofBatch0115 ProofBatch0127 ProofBatch0083 ProofBatch0123 ProofBatch0105 ProofBatch0113 ProofBatch0124 ProofBatch0112 ProofBatch0126 ProofBatch0053 ProofBatch0104 ProofBatch0014 ProofBatch0044 ProofBatch0069 ProofBatch0034 ProofBatch0064 ProofBatch0075 ProofBatch0054 ProofBatch0038 ProofBatch0096 ProofBatch0067 ProofBatch0071 ProofBatch0088 ProofBatch0011 ProofBatch0007 ProofBatch0001 ProofBatch0066 ProofBatch0078 ProofBatch0114 ProofBatch0028 ProofBatch0021 ProofBatch0052 ProofBatch0036 ProofBatch0029 ProofBatch0024 ProofBatch0055 ProofBatch0003 ProofBatch0023 ProofBatch0025 ProofBatch0037 ProofBatch0013 ProofBatch0106 ProofBatch0070 ProofBatch0130 ProofBatch0128 ProofBatch0097 ProofBatch0122 ProofBatch0119 ProofBatch0087 ProofBatch0086 ProofBatch0089 ProofBatch0076 ProofBatch0118 ProofBatch0090 ProofBatch0132 ProofBatch0085 ProofBatch0058 ProofBatch0129 ProofBatch0091 ProofBatch0048 ProofBatch0063 ProofBatch0082 ProofBatch0035 ProofBatch0031 ProofBatch0030 ProofBatch0117 ProofBatch0043 ProofBatch0100 ProofBatch0092 ProofBatch0094 ProofBatch0041 ProofBatch0045 ProofBatch0077 ProofBatch0081 ProofBatch0068 ProofBatch0022 ProofBatch0042 ProofBatch0032 ProofBatch0102 ProofBatch0121 ProofBatch0099 ProofBatch0125 ProofBatch0080.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE Require Parameters.

Module Qz3580.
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
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz119d Qz1044 Qz105e Qz11ae Qz11b3.


Import Qz357f Qz11ab Qzeed Qzc08.

(* The directory can point to storage records whose tables and vector
   headers survive the two system calls. Use just those cells as a frame. *)
Definition registry_cells (rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):=
(exists l,R l 24 /\contained_word l 24 a) \/
(exists ad r,rows ad r /\(a=ad \/exists c k,instance_segments r c k /\contained_word c k a)).

Theorem rebind_registry {F}(s t:state 64 F) hp top rows R old packet (X:word 64->N->Prop):
group_builder_inv s hp rows R old ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
heap_ptr_at t top ->aligned 3 top ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,registry_cells rows R a ->memory t a=memory s a) ->
x_separated X top rows (rebound_regions R packet) ->
xgroup_inv X t t top rows (rebound_regions R packet) packet.
Proof.
intros ((Rows & Pairs) & Regions) New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj (conj _ (conj Sep _)) _).
- assert(Old:group_state t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name & In & (Width & Row & Apart & Owned) & Rest).
assert(Same:forall c k a,instance_segments r c k ->contained_word c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(truncate_row_segments s t hp r Row Dom Byte Same)
(conj Apart(owned_terminal_segments s t hp r _ _ Row Dom Same Owned)))). }
refine(group_state_step t t hp top rows R _ Old ltac:(lia) eq_refl eq_refl (fun a _ _=>eq_refl) _ _).
+ intros b len [(H & _)|(-> & _)];auto.
+ intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(storage_packet_rebind s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End Qz3580.

Module Qz3581.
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
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz119d Qz1044 Qz105e Qz11ae Qz11b3.


Import Qz357f Qz11ab Qzeed Qzc08.


Import Qz3580 Qz171c Qzf0d Qz2114 Qz1321 Qze97 Qzc0c Qzc06 Qz670 Qz1198.
Import lemmas.
Import ListNotations.

Definition registry_segments (rows:word 64->table_instance->Prop) (R:word 64->N->Prop) p len :=
(R p len /\len<>96) \/
exists ad r,rows ad r /\((p=ad /\len=24) \/instance_segments r p len).

Lemma registry_cell_segment rows R a:
registry_cells rows R a ->exists p len,registry_segments rows R p len /\contained_word p len a.
Proof.
intros[(l & H & C)|(ad & r & H & [->|(p & len & Part & C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold contained_word;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.

Lemma registry_span {F} X (origin s:state 64 F) hp rows R out:
xgroup_inv X origin s hp rows R out ->
forall p len,registry_segments rows R p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros(((Rows & _) & Sep & _) & Below & _) p len [(H & Ne)|(ad & r & H & Case)].
- destruct(Below p len H)as(A & B & C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & Clear & _);exact(Clear p len H).
- destruct(Rows ad r H)as(_ & _ & (_ & Tr & _) & _ & A & End).
destruct Case as[(-> & ->)|Part].
+ refine(conj A(conj (N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj2(Clear ad r H)).
+ destruct(row_segment_bounds s hp r p len Tr Part)as(L & W & B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_ & _ & _ & _ & Clear);exact(proj1(Clear ad r H)p len Part).
Qed.

(* Word coverage suffices even for an unaligned intersection. *)
Lemma covered_segment_clear (p c:word 64) len k:
8<=len ->0<k ->
(forall a,contained_word p len a ->segment_apart a 8 c k) ->
segment_apart p len c k.
Proof.
unfold contained_word,segment_apart;intros W K Clear.
destruct(N.le_gt_cases (w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min (w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear (n2w i) ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.

Import Qz1149 Qz17a3 Qz1103 Qz11b7.

Definition scan_private {F}(s:state 64 F) hp tab rows R X p len :=
registry_segments rows R p len \/
directory_table_piece s hp tab 20 24 (prot_regions rows R X) p len.

Lemma scan_private_span {F} X (origin s:state 64 F) hp rows R out tab:
xgroup_inv X origin s hp rows R out ->
accounts_inv s hp tab rows R X ->
forall p len,scan_private s hp tab rows R X p len ->
88<=w2n p /\24<=len /\w2n p+len<=w2n hp /\forall c k,X c k ->segment_apart c k p len.
Proof.
intros Group (_ & Floor & Accounts) p len [J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(registry_span X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->segment_apart c k p len).
{ intros c k O;destruct(account_table_piece_apart s hp tab (prot_regions rows R X) (acc_vals rows)
(prot_regions rows R X) p len c k Accounts J (or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(Qz1103.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.

Lemma scan_private_runtime {F} X (origin s:state 64 F) hp rows R out tab bs tx msg fence first owns:
xgroup_inv X origin s hp rows R out ->
accounts_inv s hp tab rows R X ->
runtime_tables_owning s bs tx msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->
runtime_tables_owning s bs tx msg fence first (scan_private s hp tab rows R X).
Proof.
intros Group Accounts (h & old & fresh & warm & Ptr & A & Lim & BL & TL & MF & Ff & Fh & B & T & O & F0 & W & G & ND & _) Cover.
pose proof Group as(_ & _ & _ & _ & _ & _ & H & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(scan_private_span X origin s hp rows R out tab Group Accounts p len J)as(L & K & U & _);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(scan_private_span X origin s hp rows R out tab Group Accounts c k J)as(_ & Width & _ & Away).
assert(Wide:8<=len).
{ destruct Ready as(_ & _ & Stride & _).
destruct Part as[(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]];nia. }
assert(Disjoint:segment_apart p len c k).
{ apply covered_segment_clear;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))
as(b & n & D & Fit).
specialize(Away b n D);unfold contained_word in Fit;unfold segment_apart in *;lia. }
unfold segment_apart in *;tauto.
Qed.

Definition avoids_scan (P:word 64->N->Prop) (c:word 64) k:=
forall p n,P p n ->segment_apart c k p n.
End Qz3581.

Module Qz3582.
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
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz119d Qz1044 Qz105e Qz11ae Qz11b3.


Import Qz357f Qz11ab Qzeed Qzc08.


Import Qz3580 Qz17a4 Qz1147 Qz111f Qz116d.

(* An old reservation may be sliced. New allocations only need to
   start above the earlier heap and miss the new output packet. *)
Definition registry_reservations (old X:word 64->N->Prop) (hp top packet:word 64):=
forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n top /\segment_apart b n packet 96 /\
(w2n hp<=w2n b \/exists c k,old c k /\w2n c<=w2n b /\w2n b+n<=w2n c+k).

Import Qz3581.
Lemma registry_rebind_separated {F}(origin s:state 64 F) old hp top rows R out packet X (dir:word 64):
xgroup_inv old origin s hp rows R out ->registry_reservations (avoids_scan(scan_private s hp dir rows R old)) X hp top packet ->
x_separated X top rows (rebound_regions R packet).
Proof.
intros (((Rows & _) & Sep & _) & Below & _) Reserve b n Own.
destruct(Reserve b n Own)as(L & Size & Hi & Packet & Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c & k & Prior & Lo & End)].
- split.
+ intros p len [(H & _)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_ & _ & Bound);lia.
+ intros ad r H.
destruct(Rows ad r H)as(_ & _ & (_ & Row & _) & _ & _ & Bound).
split;[|right;lia].
intros p len Part;right;pose proof(row_segments_below s hp r p len Row Part);lia.
- split.
+ intros p len [(H & Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len (or_introl(or_introl(conj H Ne))));unfold segment_apart in *;lia.
+ intros ad r H;split.
* intros p len Part;specialize(Prior p len (or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold segment_apart in *;lia.
* specialize(Prior ad 24 (or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold segment_apart in *;lia.
Qed.

Lemma registry_rebind_private {F}(origin s:state 64 F) old hp rows R out packet
records zones records0 zones0:
xgroup_inv old origin s hp rows R out ->
private_storage_apart rows R records0 zones0 ->
(forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) ->
(forall b len,catalog_regions records zones b len ->catalog_regions records0 zones0 b len \/w2n hp<=w2n b) ->
outside_catalog records zones packet 96 ->
private_storage_apart rows (rebound_regions R packet) records zones.
Proof.
intros (((Rows & _) & _) & Below & _) Private Ads Zones (Packet & Apart) c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r /\instance_segments r c k) \/ (c=packet /\k=96)).
{ destruct Piece as[[(H & _)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k (or_introl H))as(A & Z).
destruct(Below c k H)as(_ & _ & End).
split.
+ intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k (or_intror H))as(A & Z).
destruct H as(ad & r & Member & Seg).
destruct(Rows ad r Member)as(_ & _ & (_ & Row & _) & _).
pose proof(row_segments_below s hp r c k Row Seg)as End.
split.
+ intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+ intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len (ad & i & Key & Zone);exact(Apart ad i b len Key Zone).
Qed.
End Qz3582.

Module Qz3583.
Import Qz670 Qz11b3 Qz17e7.
Import Qz1684.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.

Import Parameters.
Import Qz341a Qz2c1c Qz3226 Qz1c09 Qz306c Qz1149 Qz118c Qz114a Qz11b8 Qz17a8 Qz17a3 Qz11b7 Qz11b4 Qzc08 Qz159 Qz81 Qz54.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz357f Qz3582 Qz1103 Qz3581.

Lemma accounts_rebind (s t:S) hp top dir registry R old packet X:
accounts_inv s hp dir registry R old ->
registry_reservations (avoids_scan(scan_private s hp dir registry R old)) X hp top packet ->
w2n hp<=w2n packet ->w2n packet+96<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->
(forall c k,directory_table_piece s hp dir 20 24 (prot_regions registry R old) c k ->
forall a,contained_word c k a ->memory t a=memory s a) ->
accounts_inv t top dir registry (rebound_regions R packet) X.
Proof.
intros(_ & Low & A) Reserve New Fit Dom Byte Name Keep.
destruct(accounts_at_intro _ _ _ _ _ A)as(ks & ns & ord & half & AT).
refine(conj Name(conj Low (accounts_at_elim _ _ _ _ _ ks ns ord half _))).
refine(accounts_at_frame s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia) Dom Byte _ _ (fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k (accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Part) a Word).
- apply separated_from_parts;intros p len Own c k Seg.
pose proof(accounts_at_table_piece s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys & nodes & order & pos & cap & Layout & Bound & _ & _ & _ & Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private & _)|(-> & ->)]|[Held|Member]].
+ exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_introl Private)).
+ left;lia.
+ destruct(Reserve p len Held)as(_ & _ & _ & _ & [Fresh|(b & n & Prev & Start & Stop)]).
* left;lia.
* pose proof(Prev c k(or_intror Piece))as Apart.
unfold segment_apart in *;lia.
+ exact(account_table_piece_apart _ _ _ _ _ _ _ _ _ _ A Piece (or_intror(or_intror Member))).
Qed.
End Qz3583.

Module Qz3584.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3581 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

(* Only the original directory, list headers and table words must be
   carried across the prior merge and the subsequent driver. *)
End Qz3584.

Module Qz3585.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Local Example history_keeps_directory:
keeps_key(strlit "bal_accounts")after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz3585.

Module Qz3586.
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
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz119d Qz1044 Qz105e Qz11ae Qz11b3.


Import Qz357f Qz11ab Qzeed Qzc08.


Import Qz3580 Qz171c Qzf0d Qz2114 Qz1321 Qze97 Qzc0c Qzc06.
Import ListNotations.

Import Qz2c1b Qz3581 Qz11b7.
Import Qz2bfa Qz2bfb.
Import Qz1032.
Import SourceSemantics.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qze1 Qz1e Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz1614 Qz1615 Qz164a.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz1617.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz4fa Qz3b8 Qz1400 Qz890 Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz675.
Import Qz10d0 Qz5ff Qz628.
Import Qz64f Qz55 Qz56 Qz1777 Qz64e Qz629.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz6aa Qz184 Qz6a5.
Import Qz1779 Qz1439 Qz143b.
Import Qz4f5.
Import extra.
Import Qz40 Qz67 Qz42 Qz2ef Qz50 Qz154 Qz384 Qz74 Qz150 Qz51.
Import Qz1c7 Qz600 Qz62f Qz62d Qz330.
Import Qz631 Qz630.
Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz5ad Qz158 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz54b.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.

Import Qz1c.
Import Qz691 Qz682 Qz690.
Import Qz67a.
Import Qz8bf Qz8c1 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qzc09.
Import Qz177b Qz129f Qz1edc Qz2ab1.
Import Qz2b33 Qz1855 Qz1466 Qz2b34.
Import Qz2b35 Qz185a Qz2b36 Qz2766 Qz1829.
Import Qz2b37 Qz2b38 Qz1665 Qz181a Qz1783 Qze98.
Import Qz2b25 Qz271a Qz17e7 Qz1801 Qz271d.
Import Qz2b39 Qz2b3b Qz11bd.
Import Qz16af Qz2c1a Qz1435 Qzd65 Qzd62 Qz8b7 Qz140e.
Import Qz1281.
Import Qz26ec.
Import Qz1396.
End Qz3586.

Module Qz3587.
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
Import Qz5 Qz3 Qz1 Qzd4 Qz4a Qz4f Qz18 Qz159 Qz81.
Import Qz378 Qz670 Qz672 Qz6a4 Qz676 Qz189 Qz10f7 Qz10f5.
Import Qz1198 Qz119b Qz119c.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz119d Qz1044 Qz105e Qz11ae Qz11b3.


Import Qz357f Qz11ab Qzeed Qzc08.


Import Qz3580 Qz171c Qzf0d Qz2114 Qz1321 Qze97 Qzc0c Qzc06 Qz670 Qz1198.
Import lemmas.
Import ListNotations.

Import Qz3581 Qz1045 Qz54 Qz11bd Qz17a3 Qz11b7 Qz1149.


Lemma registry_through_mark {F} X (origin last en z finish sys:state 64 F) hp rows R packet tab (h:word 64):
xgroup_inv X origin last hp rows R packet ->
accounts_inv last hp tab rows R X ->
state_frame en=state_frame last ->
owns_kept (scan_private last hp tab rows R X) en z ->
state_frame sys=state_frame finish ->w2n hp<=w2n h ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->
owns_kept (scan_private last hp tab rows R X) last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(scan_private_span X origin last hp rows R packet tab Group Accounts p len Part)as(_ & _ & End & _).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold contained_word in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows & _) & _) & Below & _ & Sep & _ & Out & _).
destruct(Below packet 96 Out)as(_ & _ & Bound).
pose proof(frame_slot_offset packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold contained_word in W.
destruct Part as[[(L & Ne)|(ad & r & H & Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_ & Eq)|Apart];[congruence|unfold segment_apart in Apart;lia].
- destruct(Rows ad r H)as(_ & _ & (_ & _ & Clear & _) & Free & _).
destruct Case as[(-> & ->)|Part].
+ specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+ specialize(Clear packet 96 p len Out Part);unfold segment_apart in Clear;lia.
- pose proof(account_table_piece_apart last hp tab (prot_regions rows R X) (acc_vals rows)
(prot_regions rows R X) p len packet 96 (proj2(proj2 Accounts)) Table (or_introl Out))as Apart.
unfold segment_apart in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End Qz3587.

Module Qz3588.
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

Import Qz1c09 Qz6aa Qz177b Qzc0c Qz3417 Qz2c25 Qz3418 Qz30c9 Qz5 Qzc08 Qzc06.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Import Qz3419 Qz1620 Qz670 Qz11bd Qz8f2.

(* A target is used only for its footprint. Place the 24-byte order
   segment over a requested word and fit the other three segments
   inside one reserved 96-byte buffer. *)
Definition scan_window (base pos:word 64):table_instance:=
{|table_address:=base;table_bytes:=8;table_lanes:=1;
table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.

Lemma scan_window_cover (P:word 64->N->Prop) (tx:word 64):
(forall p n,P p n ->24<=n /\w2n p+n<=w2n tx) ->
(exists base n,P base n /\96<=n) ->
forall p n a,P p n ->contained_word p n a ->
exists q, (forall c k,instance_segments q c k ->24<=k /\
exists b len,P b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len) /\
exists c k,instance_segments q c k /\contained_word c k a.
Proof.
intros Bounds (base & size & Buf & Big) p n a Piece W.
destruct(Bounds p n Piece)as(Min & Upper).
set(i:=N.min (w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold contained_word in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base /\k=88) \/ (c=base /\k=24) \/ (c=base /\k=96) \/ (c=pos /\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists base,size;repeat split;try assumption;lia.
+ exists p,n;unfold i in *;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold contained_word;unfold i in *;lia.
Qed.
Definition clear_scan (sys:S) bs (tx arr:word 64) (P:word 64->N->Prop) :=
(forall c len,P c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
(exists base n,P base n /\96<=n) /\
(exists w prev,live_cache sys w prev /\forall b k c len,instance_segments prev b k ->P c len ->segment_apart b k c len) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready u hp r) ->
forall r,List.In r old ->forall b k c len,instance_segments r b k ->P c len ->segment_apart b k c len).

Theorem clear_scan_kept (sys s t:S) bs tx arr P:
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
clear_scan sys bs tx arr P ->
(forall q,target_clear sys bs tx arr q ->
forall c k,instance_segments q c k ->w2n arr+128<=w2n c ->
forall a,contained_word c k a ->memory t a=memory s a) ->
owns_kept P s t.
Proof.
intros Floor Key (Bounds & Buffer & (w & prev & Cache & Gap) & Rows) Keep p n a Piece W.
destruct(scan_window_cover P tx (fun b len J=>proj2(Bounds b len J)) Buffer p n a Piece W)
as(q & Cover & c & k & Seg & Cell).
assert(Limits:forall b len,instance_segments q b len ->
w2n arr+128<=w2n b /\24<=len /\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size & d & m & D & L & R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg (proj1(Limits c k Seg)) a Cell).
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
End Qz3588.

Module Qz3589.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz342c Qz3418 Qz30c9 Qz177b Qz1778 Qz8f2 Qz1620 Qzc09 Qz670 Qzc08 Qzd4 Qz4a Qz11bd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3588 Qz3581 Qz11b3 Qz11b7 Qz17a8 Qz11b8 Qz273e Qz2c25 Qz1c09 Qzc06 Qz378 Qz4f Qz6aa.
End Qz3589.

Module Qz358a.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz342c Qz3418 Qz30c9 Qz177b Qz1778 Qz8f2 Qz1620 Qzc09 Qz670 Qzc08 Qzd4 Qz4a Qz11bd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3588 Qz3581 Qz11b3 Qz11b7 Qz17a8 Qz11b8 Qz273e Qz2c25 Qz1c09 Qzc06 Qz378 Qz4f Qz6aa.

Import Qz3419 Qz2c1d.
Import finite_map.

(* The index arrays may have moved after the packet was allocated.
   Use their actual segment bounds, including at the later snapshot. *)
Theorem saved_index_clear (last z sys:S) bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:
instance_ready last hp ix ->
w2n arr+128<=w2n(table_address ix) ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,instance_segments ix b k ->oldOwn b k) ->
live_cache last ws item ->live_cache sys world item ->
(forall v q,live_cache last v q ->forall b len c k,
instance_segments ix b len ->instance_segments q c k ->w2n bs<w2n c+k ->
segment_apart b len c k) ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,instance_segments ix c len ->
w2n arr+128<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(instance_span last hp ix c len R Part)as(A & C).
destruct R as(Base & _ & Stride & Contents).
pose proof(table_contents_segments last hp _ _ _ _ Contents Base Stride c len Part)as(_ & B & _);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m (-> & ->) Part;left;unfold receipt_region_size;specialize(Span d m Part);lia.
- split.
+ exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases (w2n bs)(w2n b+k))as[High|Low].
* specialize(Cache ws item Start c len b k Part Seg High);unfold segment_apart in *;lia.
* left;specialize(Span c len Part);lia.
+ intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & (Group & _) & _ & Gap & Bounds & _ & Key & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->gas_cell sys bs i=gas_cell z bs i).
{ intros i Bound;unfold gas_cell;apply Write.
- rewrite frame_slot_offset by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->instance_ready z h0 q ->owns_kept(instance_segments q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(instance_span z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In) packet 96 p width Packet Piece0)as Away.
unfold contained_word in Cell;unfold segment_apart in Away.
apply Write;[lia|]. intros ->;rewrite frame_slot_offset in Cell by lia;lia. }
pose proof(saved_account_snapshot z sys bs tx h0 previous Rows Ready Slots
(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases (w2n b) (w2n tx))as[Early|Late].
* destruct(account_snapshot_segments z build bs tx h0 previous Rows Ready
(account_snapshot_trans z sys build bs tx Seed FromSys) ht old Table Fresh r I b k Seg Early)
as(q & Q & Piece).
destruct(proj2(Group q (in_or_app _ _ _(or_introl Q))) c len b k (Inc c len Part) Piece);[now right|now left].
* right;specialize(Span c len Part);lia.
Qed.
End Qz358a.

Module Qz358b.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import Qz342c Qz3418 Qz30c9 Qz177b Qz1778 Qz8f2 Qz1620 Qzc09 Qz670 Qzc08 Qzd4 Qz4a Qz11bd.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3588 Qz3581 Qz11b3 Qz11b7 Qz17a8 Qz11b8 Qz273e Qz2c25 Qz1c09 Qzc06 Qz378 Qz4f Qz6aa.

Import Qz3419 Qz2c1d.
Import finite_map.

Import Qz358a Qz2c1e Qzed2 Qz10e4 Qz119d Qz107e Qz1803.
Import panProps.

(* The merge keeps index segments. The mark only writes to the
   packet, which is disjoint from each segment even after growth. *)
Theorem marked_storage_clear (last origin z sys:S) bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:
xgroup_inv X origin last hp registry regions packet ->
instance_ready last hp ix ->
(forall b k,instance_segments ix b k ->X b k) ->
w2n arr+128<=w2n(table_address ix) ->
w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->
top_state z h0 oldOwn bs oldTx arr previous prior ->
oldOwn packet 96 ->
(forall b k,instance_segments ix b k ->oldOwn b k) ->
owns_kept (instance_segments ix) last z ->
memaddrs sys=memaddrs last ->be sys=be last ->
FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->
storage_cache_header sys bs ->live_cache sys world item ->
(forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
instance_ready sys tx ix /\ target_clear sys bs tx arr ix.
Proof.
intros ((_ & Sep & _) & _ & _ & _ & _ & Region & _) Ready Covered Floor Order Key Before Age Upper
Top Packet Inc Kept Dom Byte Name (q & Named & Read & Cache) Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->instance_ready sys bound ix).
{ intros bound Grow;destruct Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame last sys hp bound _ _ _ (table_lanes ix) _
Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len (Covered b len Part))as(_ & _ & End & Apart & _).
specialize(Apart packet 96 Region).
refine(eq_trans (Write a _ _) (Kept b len a Part Cell));unfold contained_word in Cell;[lia|].
intros ->;unfold segment_apart in Apart.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite frame_slot_offset in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(read_reusable_instance sys h0 ix (fresh_instance_is_reusable sys h0 ix (At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(saved_index_clear sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix
(At h0 Age) Floor Order Key Before (N.le_refl _) Upper Top Packet Inc Live Live Cache Write).
Qed.
End Qz358b.

Module Qz358c.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzd65 Qzc09 Qz1c09 Qz273a Qz107e Qz1051 Qz8b7 Qz271a Qzd4 Qz3 Qz17c Qz158 Qzd62 Qz4a Qz271d Qz18 Qz2c1b Qze1 Qz81 Qz2c1e Qz2c1d Qz1801 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz2b25 Qz8f2 Qz17e7 Qz181a Qz2766 Qz2114 Qz1778 Qz5fe Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz358b Qz3419 Qz2c38 Qz177b Qz11bd Qz11b3 Qz1c09 Qz1819 Qz1812 Qz119d Qz159.

Theorem merge_storage_reentry (initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
storage_index_protected s bs tx buf arr ->scan_headers s msg ->named_storage_index_covered s X ->
96<=bytes ->(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->
heap_ptr_at z h ->w2n h<=w2n bound ->
memaddrs sys=memaddrs s ->be sys=be s ->
FLOOKUP(globals sys)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
storage_cache_header sys bs ->live_cache sys world item ->
(forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->
exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready sys bound ix /\target_clear sys bs bound arr ix /\
w2n arr+128<=w2n(table_address ix) /\(forall b k,instance_segments ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & Apart).
pose proof(storage_index_reservation s bs tx msg fence first owns buf arr hpt st (proj1 Reg)
Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->table_bytes r=32 ->apart_from(instance_segments st)r).
{ intros r I Width;apply apart_instances;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(merge_registered_catalog initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)
as(_ & (region & Inc & Keep & _) & _).
destruct(beacon_packet_registry initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X
(instance_segments st) Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)
as(top & previous & prior & oldOwn & Top & _ & Packet & More & (limit & _ & Limit & Grow) & _).
assert(top=h)by(pose proof(proj1 Top)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(table_address st)).
{ destruct(proj1 Reg)as(hp & old & fresh & warm & H & Al & Cap & B & Gl & F & Msg & End0 & Bs & Ts & Bl & Tr & W & Group & _).
unfold heap_ptr_at in Ht,H;rewrite Ht in H;injection H as <-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr
(fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_introl I)))) Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_ & hp & parts & records & zones & old & fresh & index & A & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (start & registry' & regions & Group0 & _) & _) & _).
unfold heap_ptr_at in Ht,A;rewrite Ht in A;injection A as <-.
assert(Kept:owns_kept(instance_segments st)s z).
{ intros b k a Part Word;exact(Keep b k a (Inc b k(or_intror(or_intror Part))) Word). }
pose proof(marked_storage_clear s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X
Group0 Live Covered Low OrderB ltac:(lia) RoomB ltac:(lia) Bound Top Packet More Kept Dom Byte (eq_trans Key Name)
Cache LiveSys Write)as(Ready & Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End Qz358c.

Module Qz358d.
Import Qz2c1d Qz273a.
Import Qz17fa.
Import Qz54.
Import Qz1812.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qzd65 Qzc09 Qz1c09 Qz273a Qz107e Qz1051 Qz8b7 Qz271a Qzd4 Qz3 Qz17c Qz158 Qzd62 Qz4a Qz271d Qz18 Qz2c1b Qze1 Qz81 Qz2c1e Qz2c1d Qz1801 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz2b25 Qz8f2 Qz17e7 Qz181a Qz2766 Qz2114 Qz1778 Qz5fe Qz129f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2c20 Qz2c09 Qz273e Qz11b3 Qz11b7 Qz1803 Qz1819 Qz159.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2c21 Qz2c22 Qz177b Qzc06 Qz2c1d.

Import Qz2c23 Qz3581 Qz3586 Qz3587 Qzd65 Qz4f Qz17a4 Qz2aec Qz2763 Qz11bd.

(* A single scan supplies all the witnesses. The memory equalities here
   reach the history entry, before the next packet is allocated. *)
Definition saved_scan (sys:S) bs (arr:word 64) item (last:S) hp dir origin packet registry regions records zones X :=
exists ws pl msg,
xgroup_inv X origin last hp registry regions packet /\
accounts_inv last hp dir registry regions X /\
private_storage_apart registry regions records zones /\
scan_cache_data last ws bs pl msg X item /\
X (n2w 88)(w2n arr+128-88) /\
FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\
directory_floor sys bs hp /\
(forall top,heap_ptr_at sys top ->w2n hp<=w2n top) /\
memaddrs sys=memaddrs last /\be sys=be last /\
owns_kept (scan_private last hp dir registry regions X) last sys.

Import Qz3588 Qz3589 Qz2c38 Qze97.
Import Qz111f Qz171c.
Import Qz2c1b Qz2bfa Qz1435 Qz114a Qz2ac Qz18 Qz4a Qze3 Qzd4.

Import Qz358c Qz17ff Qz27a4 Qz3419.

Definition saved_storage (sys:S) bs tx arr (oldX:word 64->N->Prop) :=
exists ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\instance_ready sys tx ix /\target_clear sys bs tx arr ix /\
w2n arr+128<=w2n(table_address ix) /\(forall b k,instance_segments ix b k ->oldX b k).

Definition saved_scan_sources (last sys:S) hp dir packet bs arr buf records zones X :=
exists pl rows n bo tx log cell floor stop msg fence first parts,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
indexed_storage_loop_state last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
account_scan_workspace last bs tx buf arr msg owns X /\
catalog_directory last hp dir parts records zones /\
storage_index_protected last bs tx buf arr /\carries_residents last sys dir /\builder_index_origin last sys /\
storage_cache_layout last bs /\scan_headers last msg /\same_storage_index last sys /\
(exists st,FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address st)) /\
table_bytes st=60 /\catalog_instance last hp parts records zones st) /\

(forall bound,heap_ptr_at sys bound ->storage_cache_header sys bs ->saved_storage sys bs bound arr X).
End Qz358d.

Module Qz358e.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

(* The saved scan needs only separation from the old registry. Its
   original directory may have used larger zones than the current one. *)
Definition registry_clear_area (registry:word 64->table_instance->Prop)
(regions:word 64->N->Prop) (b:word 64) n:=
forall c k,regions c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b n c k.
Definition clear_records registry regions:=fun ad=>registry_clear_area registry regions ad 40.
Definition clear_zones registry regions:list_zones:=fun _ _=>registry_clear_area registry regions.




(* The earlier scan gives the backing memory. Only the reservation and
   catalog obligations for the current builder need its new layout. *)
Definition current_scan_inputs (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX records0 zones0 :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\named_storage_index_covered b X /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
(forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\
(forall c k,catalog_regions records zones c k ->catalog_regions records0 zones0 c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .
End Qz358e.

Module Qz358f.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz118c Qz114a Qz111f Qzc08 Qz670 Qzc06 Qz107e Qzed2 Qz10e4.

Import Qz1104 Qz1105 Qz1044 Qzd4 Qz4a Qz4f.
Import Qz2bf9.
Open Scope N_scope.


(* Retain just the portions of a catalog zone also covered by the
   history driver's read invariant. Both descriptions read the same
   vector header, including the capacity word. *)
Definition shared_zones (zs:list_zones)(area:word 64->N->Prop):list_zones:=
fun ad k b len=>covers_list_region (zs ad k) b len /\ covers_list_region area b len.

Lemma shared_catalog {F}(s:state 64 F) hp dir ps rs zs area:
catalog_directory s hp dir ps rs zs ->resident_reads s rs area ->
catalog_directory s hp dir ps rs (shared_zones zs area).
Proof.
intros(H & Name & Low & Bounds & Index & [At Rc Cov Sep Pair Fit]) Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l & d & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Head & Buf).
destruct(Reads ad A k)as(r & q & m & c & S & (D & _ & C) & _ & _ & _ & _ & _ & Room & Hd & Data).
rewrite Slot in S;injection S as <-.
destruct W as(D0 & Count & C0);rewrite D0 in D;injection D as <-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt heap_limit)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold vector_words;auto|]].
do 6(split;[assumption|]);split.
+ exists l,24;split;[split;assumption|lia].
+ exists d,(cap*account_list_width k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A [(p & m & Z & L & U) _].
destruct(Cov ad k p m A Z)as(q & r & Q & B & E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B [(p & m & Z & L & U) _].
specialize(Sep ad peer k p m A B Z);unfold segment_apart in *;lia.
- intros ad peer i j A B Diff b n p k [(q & m & Z & L & U) _] [(r & t & T & E & G) _].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold segment_apart in *;lia.
- intros ad k b n A [(p & m & Z & L & U) _];specialize(Fit ad k p m A Z);lia.
Qed.
End Qz358f.

Module Qz3590.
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
Import Qz111f Qz107e Qz1102 Qz114b Qz116d Qz118d Qz114a Qz118c Qz15bc Qz18 Qz670 Qzc08 Qz159 Qzc06.
Open Scope N_scope.

Import Qz11b8 Qz1149 Qz17a3 Qz11b7 Qz3581 Qz2c04 Qz11bd.

(* A directory segment is determined by the header, independently of
   which account reservations were used to certify its separation. *)
Lemma scan_directory_piece {F}(s:state 64 F) hp dir registry R X parts b n:
accounts_inv s hp dir registry R X ->
directory_table_piece s hp dir 20 24 parts b n ->
scan_private s hp dir registry R X b n.
Proof.
intros(_ & _ & Accounts)(ks & ns & ord & pos & cap & Layout & Limit & Min & Count & Sep & Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply separated_from_parts;intros p len Own c k Seg.
refine(account_table_piece_apart s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.

Theorem scan_record_index {F}(s t:state 64 F) hp top dir registry R X parts records zones:
accounts_inv s hp dir registry R X ->
catalog_directory s hp dir parts records zones ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept (scan_private s hp dir registry R X) s t ->
builder_index t top dir 20 24 parts (fun _ ad=>records ad).
Proof.
intros Accounts (_ & _ & _ & _ & Index & _) Grow D B Keep.
refine(directory_table_piece_frame s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl
(or_introl(or_introl eq_refl)) (or_introl eq_refl) _).
intros b n P a W;exact(Keep b n a(scan_directory_piece s hp dir registry R X parts b n Accounts P) W).
Qed.

Lemma scan_records_meet {F}(s:state 64 F) hp tab parts records zones more others:
catalog_directory s hp tab parts records zones ->
builder_index s hp tab 20 24 more (fun _ ad=>others ad) ->
catalog_directory s hp tab parts (fun v=>records v /\others v) zones.
Proof.
intros(H & N & L & B & Index & Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj (history_builder_meet s hp tab parts records more others Index Alt) _))))).
destruct Lists as[A C D E G I];constructor.
- intros v [R _];exact(A v R).
- intros v [R _];exact(C v R).
- intros v k b len [R _];exact(D v k b len R).
- intros v q k b len [R _][Q _];exact(E v q k b len R Q).
- intros v q k j [R _][Q _];exact(G v q k j R Q).
- intros v k b len [R _];exact(I v k b len R).
Qed.
End Qz3590.

Module Qz3591.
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
Import Qz111f Qz107e Qz1102 Qz114b Qz116d Qz118d Qz114a Qz118c Qz15bc Qz18 Qz670 Qzc08 Qz159 Qzc06.
Open Scope N_scope.

(* Only values actually stored at allocated terminals must be in both sets. *)
Lemma memory_builder_meet {F}(s x:state 64 F) top hp tab parts records more others:
builder_index s hp tab 20 24 parts(fun _ v=>records v) ->
builder_index (set_memory (memory s) x) top tab 20 24 more(fun _ v=>others v) ->
builder_index s hp tab 20 24 parts(fun _ v=>records v /\ others v).
Proof.
intros [E|(Live & ns & nx & Nodes & Next & Values)] Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks & ms & ord & half & _ & Header & _)|(_ & ms & mx & M & X & Entries)].
- pose proof(proj2(Header 64 (n2w 1) (or_intror(or_introl eq_refl))))as One.
change(Qzd4.gas_cell s tab 64=Word(n2w 1))in One;rewrite (proj2 Next) in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(Qzd4.gas_cell s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;change(Qzd4.gas_cell s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s (fun _ _ _ _ _=>eq_refl)).
Qed.


Import Qz2c05 Qz2c39 Qz2bf9 Qz31f8 Qz3229 Qz1149 Qz4a Qz54.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The two indices need not have the same allocator frontier. Transport
   the first on its own domain, then compare terminal words in memory. *)
Theorem published_resident_index (x tailfin before b:S) dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:
history_reads_within x dir (bounded_reads area tx) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
builder_index b hp dir 20 24 parts (fun _ ad=>records ad) ->
exists others,builder_index b hp dir 20 24 parts (fun _ ad=>records ad /\others ad) /\
(forall ad,records ad /\others ad ->area ad 40) /\
resident_reads b (fun ad=>records ad /\others ad) area.
Proof.
intros(top & ps & rs & zs & D & Read & _ & Lists) Past (_ & _ & _ & Write & _) Frame Low Fit Index.
assert(Keep:forall p n,directory_read_piece x top dir ps rs zs p n ->
forall a,contained_word p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(directory_piece_bounds x top dir ps rs zs D p n P)as(L & N & _).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame : memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold contained_word in W;rewrite frame_slot_offset in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(memory_builder_meet b x top hp dir parts records ps rs Index _).
destruct D as(_ & _ & _ & _ & Alt & _).
refine(directory_table_piece_frame x (set_memory (memory b) x) top top dir 20 24 3 ps ps rs Alt
(N.le_refl _) eq_refl eq_refl eq_refl (or_introl(or_introl eq_refl)) (or_introl eq_refl) _).
intros p n P;exact(Keep p n (or_introl P)).
- split;[intros ad [_ A];exact(proj2(Read ad 40 (or_intror(or_introl(conj A eq_refl)))))|].
pose proof(resident_reads_frame x b top dir ps rs zs _ Lists Keep)as After.
intros ad [_ A] k;refine(resident_list_enlarge b (bounded_reads area tx) area _ _ _ _ (After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End Qz3591.

Module Qz3592.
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


Import Qz1783 Qz358f Qz2bf9 Qz1102 Qz3590 Qz1147 Qz1180 Qz118b Qz116d Qz17ff Qz1104 Qz111f Qz107e.

(* An independent directory index can restrict the records. The read
   invariant can restrict the storage assigned to each account list. *)
Lemma refine_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones ->Prop)
more (others:word 64->Prop) area top:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
heap_ptr_at s top ->builder_index s top dir 20 24 more (fun _ ad=>others ad) ->
resident_reads s others area ->
(forall ps rs zs, catalog_directory s top dir ps rs zs ->extra top ps rs zs ->
next top ps (fun ad=>rs ad /\others ad) (shared_zones zs area)) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & H & Dir & Rows & Tx & Group & Ready & Sep & Name & Bytes & Low & Live & Apart & Away & Safe & Floor & Bound & Scan & ((Prot & Warm) & E) & IX) Hp Alt Reads Step.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
set(rs:=fun ad=>records ad /\others ad);set(zs:=shared_zones zones area).
assert(P:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region parts rs zs b k).
{ intros b k (Cov & Rec & Z);split;[exact Cov|split].
- intros ad [A _];exact(Rec ad A).
- intros ad j p len [A _] [(q & m & Q & L & U) _].
specialize(Z ad j q m A Q);unfold segment_apart in *;lia. }
assert(Table:forall r,catalog_separates_table parts records zones r ->catalog_separates_table parts rs zs r).
{ intros r R b k K;exact(P b k (R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply shared_catalog.
+ exact(scan_records_meet s top dir parts records zones more others Dir Alt).
+ intros ad [_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r (Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+ destruct Floor as(L & A & Z);split;[exact L|split].
* intros ad [R _];exact(A ad R).
* intros ad j b k [R _] [(q & m & Q & B & U) _];specialize(Z ad j q m R Q);lia.
+ split;[exact Bound|split].
* destruct Scan as(B & X & C & Y & K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
* split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W & warm & Rep & All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A & B);exact(conj A(Table r B)).
Qed.
End Qz3592.

Module Qz3593.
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


Import Qz1783 Qz358f Qz2bf9 Qz1102 Qz3590 Qz1147 Qz1180 Qz118b Qz116d Qz17ff Qz1104 Qz111f Qz107e.


Import Qz3591 Qz3592 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz3582 Qz1159.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem published_scan_clear (x tailfin before b:S) dir area tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor owns oldX X hp0:
history_reads_within x dir (bounded_reads area tx) ->
(forall p len,covers_list_region area p len ->area p len) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
let bytes:=w2n stop-w2n packet in
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) ->
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
(forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\
(forall c k,catalog_regions records zones c k ->
catalog_regions (fun ad=>area ad 40) (fun _ _=>area) c k \/w2n hp0<=w2n c) /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_ & hp & parts & records & zones & old & fresh & index & H & (_ & _ & _ & _ & I & _) & _).
destruct(published_resident_index x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first
hp parts records Read Past Pub Frame Low Fit I)as(others & Alt & Ad & Lists).
refine(refine_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _
parts _ area hp Scan H Alt Lists _).
intros ps rs zs D (Res & ix & Name & Width & Ready & Protected).
split;[exact Res|split;[intros ad [_ A];left;exact(Ad ad A)|split]].
- intros c k (ad & i & [_ A] & _ & Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov & Rec & Z);split;[exact Cov|split].
+ intros ad [A _];exact(Rec ad A).
+ intros ad j q m [A _] [(r & t & R & L & U) _].
specialize(Z ad j r t A R);unfold segment_apart in *;lia.
Qed.
End Qz3593.

Module Qz3594.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Definition current_reservations (sys b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp0 oldX :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
exists X,
storage_index_protected b bs tx buf arr /\message_warm_order b msg /\named_builder_indices_apart b /\
storage_index_origin sys b /\named_storage_index_covered b X /\
account_scan_workspace b bs tx buf arr msg owns X /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations oldX X hp0 hp packet /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) .

Theorem current_from_publication (sys x tailfin before b:S) bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first
hp oldX registry regions:
history_read_seed sys (bounded_reads (bounded_reads (registry_clear_area registry regions) tx)) ->
(forall area,history_read_seed sys (bounded_reads area) ->history_reads_within x dir area) ->
prior_segment_frame x tailfin tx ->
history_source_publication tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->
state_frame b=state_frame before ->
w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->
current_reservations sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->
current_scan_inputs sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX
(clear_records registry regions) (clear_zones registry regions).
Proof.
intros Seed At Past Pub Frame Low Size (X & P & W & A & O & C & Work & Scan).
exists X;do 6(split;[assumption|]).
refine(published_scan_clear x tailfin before b dir (registry_clear_area registry regions) tx packet stop bs pl rows n bo arr log buf msg fence first
cell floor _ oldX X hp (At _ Seed) _ Past Pub Frame Low Size Scan).
intros p len (q & m & Q & L & U) c k K;specialize(Q c k K);unfold segment_apart in *;lia.
Qed.
End Qz3594.

Module Qz3595.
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
Import Qz111f Qz107e Qz1102 Qz114b Qz116d Qz118d Qz114a Qz118c Qz15bc Qz18 Qz670 Qzc08 Qz159 Qzc06.
Open Scope N_scope.

Import Qz11b8 Qz1149 Qz17a3 Qz11b7 Qz3581 Qz2c04 Qz11bd.


Import Qz2bf9 Qz2c39 Qz11b3 Qz17e1 Qz17a4 Qz1104 Qz1105.

(* The directory, account index and resident vectors all avoid the
   saved storage registry. The protected region can be larger than
   the live words that need to survive the merge. *)
Lemma private_scan_reads {F}(origin s:state 64 F) hp tab parts records zones bs X registry R packet
(area:word 64->N->Prop):
xgroup_inv X origin s hp registry R packet ->
accounts_inv s hp tab registry R X ->
catalog_directory s hp tab parts records zones ->
private_storage_apart registry R records zones ->
account_index_tables_covered s bs X ->
(forall b len,(forall c k,R c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b len c k) ->area b len) ->
catalog_reads_within s hp tab parts records zones (bounded_reads area hp).
Proof.
intros((_ & Sep & _) & _) (_ & _ & Accounts) Dir Private Ind Clear.
pose proof Dir as(H & _ & _ & _ & _ & Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,catalog_regions records zones b len ->bounded_reads area hp b len).
{ intros b len Z;split.
- destruct Z as(ad & j & A & J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(directory_piece_bounds s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A & ->)|(ad & j & A & Slot & ->)]].
+ refine(account_table_piece_apart s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad & r & V & W)];[now left|right;right;exists ad,r;auto].
+ exact(proj1(Private c k K)b A).
+ destruct(catalog_header_cover s hp parts records zones ad j b Lists A Slot)as(p & n & Q & L & U).
pose proof(proj2(Private c k K)p n (ex_intro _ ad (ex_intro _ j(conj A Q))))as Away.
unfold segment_apart in *;lia.
- split.
+ intros r Name Ready b len B.
destruct(Sep b len (Ind hp r H Ready (or_intror Name) b len B))as(_ & _ & End & Regions & Rows).
split;[exact End|apply Clear];intros c k [P|(ad & v & V & W)].
* exact(Regions c k P).
* exact(proj1(Rows ad v V)c k W).
+ intros ad A k;refine(resident_list_enlarge s (zones ad k) _ ad _ _ _ (At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End Qz3595.

Module Qz3596.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz1149 Qz114a Qz111f Qz1102 Qz676 Qz66f Qz189 Qz5ae Qz16b Qz675 Qz184 Qz159 Qz670 Qz1045 Qz4a Qzd4 Qz1 Qz672 Qz1105.

Open Scope N_scope.


Import Qz118c Qz3590 Qz3595 Qz358d Qz358e Qz3581 Qz2c05 Qz2c39 Qz2bfa Qz11bd Qz2bf9 Qz17e1 Qz11b7 Qz11b3 Qz17a4 Qzc09 Qz107e Qz1104 Qzc06 Qzc08 Qz5 Qz54 Qz3418.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The directory locations can be recovered from its five header
   fields without assuming the account records themselves are frozen. *)
Lemma recorded_table_piece (s t:S)hp top tab segments more records zones registry R X b len:
accounts_inv s hp tab registry R X ->
catalog_directory s hp tab segments records zones ->
owns_kept (scan_private s hp tab registry R X) s t ->
directory_table_piece t top tab 20 24 more b len ->
directory_table_piece s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(directory_index_layout s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(Head:directory_table_piece s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Off;unfold gas_cell;apply(Same tab 88);[exact(scan_directory_piece s hp tab registry R X segments tab 88 Ac Head)|];unfold contained_word.
pose proof(directory_piece_bounds s hp tab segments records zones Dir tab 88 (or_introl Head))as(_ & _ & Fit).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' & ns' & ord' & pos' & cap' & Layout' & End' & _ & Cap' & _ & Piece).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Layout' as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite (Header 32) in Keys' by lia.
rewrite (Header 40) in Nodes' by lia.
rewrite (Header 48) in Order' by lia.
rewrite (Header 80) in Cap' by lia.
rewrite Keys in Keys';injection Keys' as <-.
rewrite Nodes in Nodes';injection Nodes' as <-.
rewrite Order in Order';injection Order' as <-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
Qed.
End Qz3596.

Module Qz3597.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qz3594 Qz11df Qzed2 Qz10e4 Qz357e.

Lemma storage_at_builder (sys before b:S) p bs tx arr oldX msg fence first owns:
heap_ptr_at sys tx ->code sys=guest_table ->reached body sys p before ->
state_frame b=state_frame before ->
high_target_words sys sys before bs tx arr ->
saved_storage sys bs tx arr oldX ->
runtime_tables_owning b bs tx msg fence first owns ->
storage_index_origin sys b /\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through (ix & Name & Size & Ready & Clear & Floor & Covered)
(top & old & fresh & warm & Ptr & _ & _ & _ & F & G & H & I & _).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(reached_domain _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(reached_be _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix))).
{ change(FLOOKUP(globals(state_frame b))(builder_index_name true)=Some(ValWord(table_address ix))).
rewrite Frame;exact(eq_trans(proj1(system_reached_builder_globals sys before p Code Site)) Name). }
assert(Live:instance_ready b top ix).
{ pose proof Ready as(Base & Width & Wide & Contents).
refine(conj Base(conj Width(conj Wide(table_contents_frame sys b tx top _ _ _ (table_lanes ix) _
Contents ltac:(lia) Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(instance_span sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia) a Cell)). }
split;[exact(storage_index_origin_from_row sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite <-(reusable_address_unique b top hp ix q (fresh_instance_is_reusable b top ix Live)
(fresh_instance_is_reusable b hp q R) Same);exact Covered.
Qed.
End Qz3597.

Module Qz3598.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qz3594 Qz3597 Qz357e.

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
End Qz3598.

Module Qz3599.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qz8c3 Qz118b Qz3 Qz1edc Qz1 Qz18 Qz15c7 Qz13a0 Qz3419 Qz30c9 Qz5 Qz2ab1 Qzc08 Qz8f2 Qz11bd Qz159 Qz129f Qz10e4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1395 Qzf0d Qz181a Qz1803 Qz17fa Qz1783 Qz107e Qz180d Qz1812 Qz1819 Qz2c22 Qzed2 Qz3597 Qz358d.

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
End Qz3599.

Module Qz359a.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz1149 Qz114a Qz111f Qz1102 Qz676 Qz66f Qz189 Qz5ae Qz16b Qz675 Qz184 Qz159 Qz670 Qz1045 Qz4a Qzd4 Qz1 Qz672 Qz1105.

Open Scope N_scope.


Import Qz118c Qz3590 Qz3595 Qz358d Qz358e Qz3581 Qz2c05 Qz2c39 Qz2bfa Qz11bd Qz2bf9 Qz17e1 Qz11b7 Qz11b3 Qz17a4 Qzc09 Qz107e Qz1104 Qzc06 Qzc08 Qz5 Qz54 Qz3418.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3596 Qz17ff Qz1147 Qz116d Qz1806 Qz180d.

Definition away_index ix (b:word 64) len :=
forall c k,instance_segments ix c k ->segment_apart b len c k.

(* Freeze the directory and its live list allocations against the saved
   storage index. This property can be transported by the same driver
   as the private registry read bound. *)
End Qz359a.

Module Qz359b.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qzed2 Qz10e4 Qz15bf Qz15bc Qz2bf9 Qz359a Qz17c Qz180d Qz11df.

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
End Qz359b.

Module Qz359c.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qz3594 Qz3597 Qz357e.

Import Qz3598 Qz3599 Qz359a Qz359b Qz15bf Qzed2 Qz10e4.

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
End Qz359c.

Module Qz359d.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qz359a Qz359b Qz3597 Qz2c22 Qz2c1d Qz180e Qz17fa Qz2bfa Qzed2 Qz10e4.

(* The previous scan is the common source for both index identities.
   Use its actual catalog when seeding the driver, since the predicate
   describing the protected regions need not be unique. *)
End Qz359d.

Module Qz359e.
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

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz15b3 Qz1120 Qz1149 Qz1119 Qz1103 Qz118d Qz15b5.
Import Qz672 Qz189 Qz1102 Qz631 Qz111e Qz64a Qz673.
Import Qzc08 Qz359a Qzc06 Qz675.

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
End Qz359e.

Module Qz359f.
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


Import Qz1783 Qz358f Qz2bf9 Qz1102 Qz3590 Qz1147 Qz1180 Qz118b Qz116d Qz17ff Qz1104 Qz111f Qz107e.

Import Qz359a Qz359e Qz1149.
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
End Qz359f.

Module Qz35a0.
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


Import Qz1783 Qz358f Qz2bf9 Qz1102 Qz3590 Qz1147 Qz1180 Qz118b Qz116d Qz17ff Qz1104 Qz111f Qz107e.


Import Qz3591 Qz3592 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz3582 Qz1159.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz359a Qz359f Qz118c Qz1149 Qz114a.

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
End Qz35a0.

Module Qz35a1.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz3588 Qz2c23 Qz3419 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qz3594 Qz3597 Qz357e.

Import Qz3598 Qz3599 Qz359a Qz359b Qz15bf Qzed2 Qz10e4.

Import Qz359c Qz35a0 Qz3228 Qz3226 Qz2c27 Qz3227 Qz2c04 Qz15bc Qz17fd Qz16af Qz11df.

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
End Qz35a1.

Module Qz35a2.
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

Import Qz1c09 Qz6aa Qz177b Qzc0c Qz3417 Qz2c25 Qz3418 Qz30c9 Qz5 Qzc08 Qzc06.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* A prior inner is separate from the block rows even after read-mark
   relocation. A writer may use the snapshot at its own entry. *)
Import Qz3419 Qz1620 Qz670 Qz11bd Qz8f2.

Import Qz3588 Qz3581 Qz3549 Qzf0d Qze97.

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
End Qz35a2.

Module Qz35a3.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz35a2 Qze97 Qz8c5 Qz182f Qz1395 Qz171c Qzed2 Qz10e4 Qzd5d Qz17e1 Qz17d7.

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
End Qz35a3.

Module Qz35a4.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz35a2 Qze97 Qz8c5 Qz182f Qz1395 Qz171c Qzed2 Qz10e4 Qzd5d Qz17e1 Qz17d7.


Import Qz35a3.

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
End Qz35a4.

Module Qz35a5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd65 Qz8b7 Qzd62 Qz1569 Qz15bc Qz1321 Qz1765 Qz2756 Qz275a Qz139d Qz54 Qz3226 Qz3228 Qzf0d Qzc08 Qz2114 Qz16da Qz159 Qz2b2c Qz170a.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35a2 Qz3549 Qz3588 Qz3229 Qz182f Qz15bf Qz8f2.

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
End Qz35a5.

Module Qz35a6.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz2c23 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz31f8 Qz3229 Qz1104.

Import Qz3594 Qz3597 Qz357e.

Import Qz3598 Qz3599 Qz359a Qz15bf Qzed2 Qz10e4.

Import Qz359c Qz35a0 Qz3228 Qz3226 Qz2c27 Qz3227 Qz2c04 Qz15bc Qz17fd Qz11df.


Import Qz35a3 Qz35a4 Qz35a2 Qz35a1 Qz35a5 Qz3525 Qz2753 Qz3596 Qz2c09 Qz3419 Qz3588 Qz31f4 Qz359b Qzc06 Qz16af Qz182f Qz180d Qz3549 Qz17fa Qz2bf9.
End Qz35a6.

Module Qz35a7.
Import Qz2c20 Qz2c21.
Import Qz3544.
Import Qz344e.
Import Qz2c04 Qz2756.
Import Qz342b.
Import Qz2c0f.
Import Qz3419 Qz8f2.
Import Qzc09 Qz2b35.
Import Qz3418 Qz30c9 Qz4a.
Import Qz342c.
Import Qz30c1.
Import Qz30bf.
Import Qz30c0 Qz2ab1.
Import Qz30be.
Import Qzc06.
Import Qz2c35 Qz1094.
Import Qz31dc Qz170a Qzf0d.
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

Import Qzd65 Qz1c09 Qz273e Qz2697 Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz140e Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz344b Qz344c Qz2c1f Qz3412 Qz3417 Qz1ef9 Qz17c Qze1 Qze3 Qz23 Qz18 Qzc0c Qzd4 Qz177b Qz11bd Qz6a5 Qz6aa.
Import Qz344d Qz3261 Qz3220.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3545 Qz357f Qz3580 Qz3583 Qz3582 Qz111f Qz1149 Qz1783 Qz17a4 Qz1803 Qz17e7 Qz1147.

Import Qz3581 Qz3584.

Import Qz13ac Qz17c Qz1051 Qz1101 Qz19ab Qz1c7 Qz54.

Import Qz3585 Qz358d Qz2c23 Qz8f2.

Import Qz358e Qz3593 Qz2c05 Qz2c39 Qz3229 Qz1104.

Import Qz3594 Qz3597 Qz357e.

Import Qz3598 Qz3599 Qz359a Qz15bf Qzed2 Qz10e4.

Import Qz359c Qz35a0 Qz3228 Qz3226 Qz2c27 Qz3227 Qz2c04 Qz15bc Qz17fd Qz11df.


Import Qz35a3 Qz35a4 Qz35a2 Qz35a1 Qz35a5 Qz3525 Qz2753 Qz3596 Qz2c09 Qz3419 Qz3588 Qz31f4 Qz359b Qzc06 Qz16af Qz182f Qz3549 Qz17fa Qz2bf9.


Import Qz306c Qz10e3 Qz1393 Qz2c3a Qz2c29 Qz177b Qz1620 Qz180d Qz3418 Qz3463 Qz342c Qz31f8.

(* The account index itself is a permitted preservation target. Its
   header suffices to identify any ready instance at the next builder. *)
End Qz35a7.

Module Qz35a8.
Import Qz3406.
Import Qz33a5.
Import Qz33a2.
Import Qz33a1.
Import Qz3290.
Import Qz2c23 Qz2c21.
Import Qz3545.
Import Qz2c04 Qz118d.
Import Qz3546.
Import Qz342b.
Import Qz3547 Qz31f4 Qz3411 Qz2c05 Qz2c39 Qz1783 Qz2756.
Import Qz129f Qz16b1 Qz6a5.
Import Qz3548.
Import Qz31f8.
Import Qzf Qz3549 Qzf0d Qz234d Qz673 Qz2faa Qz2e2c Qzf46 Qz182f.
Import Qz3419 Qz11bd Qzc08.
Import Qz354d.
Import Qz354e.
Import Qz345e.
Import Qz345d.
Import Qz344f Qz3450 Qz2ac.
Import Qz30ca Qz30c9 Qz3229.
Import Qzd4 Qz2c35 Qz1094.
Import Qz2c25.
Import Qz2c22 Qz2c1e.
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
Import Qz10e4 Qz1edc Qz354f Qz3550 Qz2797 Qzd65 Qz1c09 Qz273e Qzcb8 Qz107e Qz1051 Qz8b7 Qzf0c Qz3 Qz1 Qz1e6f Qz1393 Qzcc3 Qz450 Qzd62 Qz44f Qz4a Qz1b4 Qz8b1 Qz23 Qz31b Qzcc2 Qz178e Qz1638 Qzcca Qz18 Qz186f Qz1da Qzdf7 Qz8e9 Qz2e5 Qz17ec Qz5d5 Qz15af Qzd78 Qze1 Qz81 Qz54 Qz1050 Qz3220 Qz3563 Qz356c Qz3463 Qz344e Qz356d Qz3262 Qz357e Qz3076 Qz3261 Qz31b3 Qz2faa Qz2fac Qz2e2c Qz15bf Qzd66 Qz1dc1 Qz321 Qz3b4 Qz60b Qze3 Qz5 Qz670 Qzc08 Qz1e Qz3b9 Qz8f2 Qz1425 Qz13ac Qz1f4c Qz140e Qz628 Qz2e54 Qz5ff Qz159 Qz1400 Qz22e7 Qz118e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The residual writer proofs receive the actual launch, driver and
   incorporation witnesses together, including the registered packet. *)
Import Qz3413.
Import Qz358e Qz3581 Qz3588 Qz358d Qz322d Qz2c29 Qz22f1 Qz322a Qz182f.

Import Qz3596 Qz359c Qz359d Qz2c22 Qz189a.

Import Qz35a1 Qz3597 Qz359a Qz3594 Qz3419 Qz1803 Qz357e Qz2c05 Qz2c39 Qz3226 Qz159.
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

Import Qz35a6 Qz35a7 Qz1765 Qz15bc Qz3581 Qz35a5 Qz15c3.
End Qz35a8.

Module Qz35a9.
Import Qz3.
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
Import Qzd65 Qz8b7 Qzd4 Qz1 Qz1e6f Qzd62 Qz19d2 Qz2df7 Qz23 Qz18 Qz3b3 Qz1fe2 Qzdbd Qz2df9 Qz382 Qz164a Qz1e08 Qz2e5c Qz2e5b Qz2ac Qz5d5 Qz81 Qz3510 Qz3512 Qz352b Qz3511 Qz348c Qz1620 Qz1d2a Qzd66 Qzf7 Qz5 Qz1e Qz8f2 Qz159 Qz1615 Qz19d1 Qz1e5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz352c Qz1659 Qz17c Qz6ad Qzfda Qzd54 Qz1776 Qzf0d.

Import alignment.

Import HostMemory.
Import Qz352d Qz3220 Qz3513 Qz351d Qz3218 Qz321a Qz44f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1e Qze1 Qze3 Qz54 Qz1 Qz382 Qz175 Qz164a Qz1d27 Qz1659 Qz1d28 Qzd65 Qzf0d Qzd66 Qzd62 Qz3b3 Qz4a2 Qz8b7 Qz13ac Qz118e Qz15bc Qz1394 Qz140e Qzd57 Qzd5d Qzd4f Qzd5e Qz378 Qzddd Qz159 Qz81 Qz8f2 Qzd52 Qzd4 Qz1656 Qz1615 Qzccc Qz1da Qz1393.
Import Qz1620 Qz4a Qz6ac Qz8b8 Qz23 Qzf7.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1d29 Qz15c3.
Import Qz670 Qz107e.
Open Scope N_scope.


Import Qz352e Qz3302 Qz3301 Qz1398 Qz3325 Qzd77 Qz26ba Qz3328.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached process_body en p z ->creation_journal_names z log) ->
wrapper_packet_origin start lower process_body en msg packet ->reached Qz1e.entry_call start process_body en ->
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
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1e.entry_call start route_site route ->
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
assert(Visit:reached Qz1e.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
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
End Qz35a9.

Module Qz35aa.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd65 Qzd4 Qz1e6f Qze48 Qz1471 Qz158 Qz1664 Qz184e Qzd52 Qz1524 Qzdcb Qz1551 Qz184 Qzc0c Qz1683 Qze97 Qz1844 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz1e5d.
Open Scope N_scope.


Import Qz3212 Qz1466 Qz68b Qzebc Qze96 Qz189 Qz16b Qz1556 Qz1684 Qzf0d Qz2011.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzd65 Qz1c12 Qz1f0a Qz1c09 Qz1f38 Qz26ec Qz8b7 Qzd4 Qz1e6f Qzd52 Qz22f1 Qz3212 Qz3217 Qzd66 Qzf0d Qz670 Qzc08 Qz8f2 Qz1e5d.
Open Scope N_scope.

Import Qz3218.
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
End Qz35aa.

Module Qz35ab.
Import Qz4f5 Qz56.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz1d4e Qz1e57 Qz1d52 Qz1d6e Qz616 Qz2b5 Qz1ba Qz55.
Definition auth_start (p:prog 64):=match p with
| Dec k _ _ _=>bool_decide(k=strlit "auths")
| _=>false end.
Local Example outside_auth_start:forallb(excluded_entry auth_start sender_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter auth_start pure_statement (preserves_key journal_key 10) deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem prefix_journal_count {F}(en gate:state 64 F):
mapped en ->reached deleg_body en after_set_for gate ->
FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:auth_start after_set_for=true)by reflexivity.
pose proof(marked_delegation_lexical auth_start en gate _ outside_auth_start (proj1 M) R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y Eq E;unfold P in *;now rewrite (f_equal snd Eq:globals y=globals x). }
refine(before_setter_sound auth_start pure_statement (preserves_key journal_key 10) deleg_body en P Same _ _ _ checked_auth_prefix
en after_set_for gate (lr0 _ _) eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
exact(Same x z (arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o(proj1 Mx) E) Live).
- intros q f xs Off Write Here x body ls rt o z Path Live (vs & Args & Look & Tick) E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
rewrite (proj1 Mx) in Look.
exact(eq_trans(preserves_key_sound journal_key 10 f Write vs body ls rt Look (set_locals ls(dec_clock x)) z o (proj1 Mx) E) Live).
Qed.
End Qz35ab.

Module Qz35ac.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Import Parameters SourceSemantics.
Import Qz378 Qz1d18 Qz1456 Qz16af Qz170e Qz170b.

Import Qz1d1a Qz48f Qz491 Qze01.
Import Qz31e Qz1d1b Qzab0 Qzef Qz323.
Import asm.
Import panLang.
Import Qzf7 Qz1d4c Qz1d19 Qz48e Qzde Qz66f Qz672 Qz1c6.
Import extra.
Import Qz1d1c Qz1d4d Qz19d2 Qz5ad.
Import Qz1c7 Qze50 Qz1d4f Qz1d30 Qz4f5.
Import Qz1d51.
Import Qz1d52 Qz477 Qz8b8.
Local Opaque evaluate guest_table.
Import Qz1d6e Qz35ab Qz1ba.
Local Opaque authorizations_loop.
Theorem authorization_count_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
pose proof(prefix_journal_count s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz35ac.

Module Qz35ad.
Import Qz35aa.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd65 Qzd4 Qz1e6f Qze48 Qz1471 Qz158 Qz1664 Qz184e Qzd52 Qz1524 Qzdcb Qz1551 Qz184 Qzc0c Qz1683 Qze97 Qz1844 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz1e5d.
Open Scope N_scope.


Import Qz3212 Qz33a9 Qz1466 Qz68b Qzebc Qze96 Qz189 Qz16b Qz1556 Qz1684 Qzf0d Qz2011.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma owner_cache_clear (s:S)bs arr tx log:
owner_journal s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_ & rn & Name & _ & Targets) world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name) N)as Same;injection Same as <-.
destruct(Targets i Lt)as(tab & key & val & Cell & _ & _ & off & Member & (_ & At)).
rewrite Slot in Cell;injection Cell as <-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.

Definition untouched_storage (s:S) tx fence:=
storage_before s tx fence /\forall tab,gas_cell s tx 32=Word tab ->gas_cell s tab 64=Word(n2w 1).

Theorem untouched_storage_rows (s:S)bs pl rows count bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->untouched_storage s tx fence ->owner_journal s tx log ->
exists address,floored_live s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(fresh_storage_rows s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)
as(address & prior & (rn & State) & Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End Qz35ad.

Module Qz35ae.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qzd65 Qzd4 Qz1e6f Qze48 Qz1471 Qz158 Qz1664 Qz184e Qzd52 Qz1524 Qzdcb Qz1551 Qz184 Qzc0c Qz1683 Qze97 Qz1844 Qzc08 Qz6a5 Qzd60 Qz8c5 Qz1e5d.
Open Scope N_scope.


Import Qz3212 Qz33a9 Qz1466 Qz68b Qzebc Qze96 Qz189 Qz16b Qz1556 Qz1684 Qzf0d Qz2011.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz35ad Qz19d1 Qzddd Qzc06 Qz4a.
Import lemmas.

Lemma initial_untouched_storage (s:S)bs tx fence:
cold_message_rows s bs tx fence ->storage_before s tx fence ->untouched_storage s tx fence.
Proof.
intros(old & fresh & _ & Tr & Ready) Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr & _ & (_ & Field) & Empty & _).
rewrite Slot in Field;injection Field as <-.
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & (_ & Cell) & _).
change(gas_cell s tx 32=Word(table_address outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(cold_storage_count s fence outer R Empty)as Zero.
destruct R as(_ & _ & _ & _ & _ & _ & _ & _ & [(Lay & Head & _)|(pos & next & ((Lay & _) & _) & Range & Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
rewrite(proj2 Zero)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia.
Qed.

Lemma untouched_at_open (s en after:S)bs tx fence packet stop h:
cold_message_rows s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->untouched_storage after tx fence.
Proof.
intros Cold Storage Below [P Q _ [Grow _] _ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as <-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)
by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(carried_storage_before s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(initial_untouched_storage s bs tx fence Cold Storage))as Next.
destruct Storage as(addr & _ & (_ & Field) & _ & Floor & Bound).
intros tab Slot;unfold gas_cell in *.
rewrite Keep in Slot by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as <-.
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.

(* The opening proof fixes the outer table. Only its root, allocation
   cursor and transaction slot must survive the preparation prefix. *)
Definition storage_header_frame (s t:S) tx:=
forall tab,gas_cell s tx 32=Word tab ->
gas_cell t tx 32=Word tab /\gas_cell t tab 56=gas_cell s tab 56 /\
gas_cell t tab 64=gas_cell s tab 64.

Lemma untouched_by_frame (s t:S)tx fence:
untouched_storage s tx fence ->storage_header_frame s t tx ->
memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
untouched_storage t tx fence.
Proof.
intros ((tab & _ & (Dom & Field) & Root & Bounds) & Next) Frame D T.
destruct(Frame tab Field)as(Link & Rt & Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold root_known_empty;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as <-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Qz35ae.

Module Qz35af.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.

Import Qz16ea Qz1837 Qzc0c Qz184 Qzd60 Qz35ad Qz35ae Qz1e5d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_outside_message (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_interval e site bs tx msg fence first hp top owns fence (w2n first-w2n fence)
Group H Last Grow (N.le_refl _) (or_introl Owned) Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
fence (w2n first-w2n fence) b len Owned Seg)as Away.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz35af.

Module Qz35b0.
Import lemmas.
Import Qz3310 Qz35af Qz34f2 Qz35ad Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3307 Qz330f Qz330e Qz3218 Qz3302 Qz3305 Qz4f.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.
Definition depth_journal (s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s /\
fee_links tx log s /\untouched_storage s tx fence.

Lemma depth_journal_frame (s t:S):
frame_record ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep (D0 & Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp & old & fresh & warm & Ptr & Al & Max & _ & _ & Fm & Msg & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:preserves_phrase depth_prepare en depth_journal depth_prepare).
{ refine(depth_prepare_from_two_calls_hi en ev msg depth_journal M A R C (proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own) _).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(entry_reached depth_prepare en site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia) _).
exact(depth_journal_frame x (set_locals ls(dec_clock x)) R Own (path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl (fun _ _ _=>eq_refl) Dx). }
apply(Plan en r z (reached_root _ _) Seed Exec);destruct r;exact Flow || contradiction.
Qed.
End Depth.
End Qz35b0.

Module Qz35b1.
Import Qzd52.
Import Qz3317 Qz35b0 Qz35af Qzdcb Qz1ba.
Import Qz1e1b Qz1e1a.
Import Qz1d2e Qz1864 Qzd62 Qz1659 Qz9d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d2b Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz4f5 Qz2025 Qz3 Qz201c Qzcf7 Qzaa2 Qz17b Qz8b1 Qz477 Qz18 Qz1c6c Qz2ac Qz81 Qz55 Qz60c Qz5 Qz86 Qz173.

Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz86.global_env F (arithmetic_reader 12)).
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


Import Qz3310 Qz330f Qz3307 Qz1d34 Qz3218 Qz3302 Qz8b8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal (en z:S) r:
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(dispatch_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall gate,reached dispatch_body en dispatch_alloc gate ->P gate ->dispatch_warm_header gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->calls_here site f args ->
reached dispatch_body en site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms (f_equal snd E) Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k (strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
gas_cell t ev 112=gas_cell s ev 112 ->Live R t).
{ intros R Reg s t Ms (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St) hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R (proj1 Gr) Reg Ptr Top (proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try (apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h & _ & _ & _ & Ptr0 & _ & _ & _ & _ & Lo & Fit & End & _).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite frame_slot_offset in Away by(pose proof(w2n_lt h);lia);lia. }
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
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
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
+ pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(SiteEv:active_child s ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
* destruct q;try discriminate Msg;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_message_offset _ _ Msg)as(i & Inside & ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(dispatch_message_store_argument en s ev msg _ (proj1 M) Active Slot Link At Msg)as Named.
destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body FEMPTY dispatch_message_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Msg v V)as[w ->].
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al (conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a _;exact(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))a).
-- unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (increment_eval s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & _ & _ & _ & Ph & _ & _ & _ & _ & _ & Room & Top & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as <-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite frame_slot_offset in E by lia;lia.
* destruct q;try discriminate Frame;pose proof(normal_store_flow _ _ _ _ _ Run Good)as ->.
destruct(dispatch_frame_offset _ _ Frame)as(i & Inside & ->).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr _ Al (conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl) Dom Byte _ _).
-- unfold heap_ptr_at;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(store_above s t _ _ (ev+n2w i)%w scratchStart Ms (gas_address_eval s _ ev i SiteEv)
ltac:(rewrite frame_slot_offset by(destruct Cells;lia);pose proof(proj1 Rec);lia) Run a ltac:(lia)).
-- destruct(Qz1d2c.store_value _ _ _ _ Run)as[v V].
destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Frame v V)as(w & ->).
unfold gas_cell;apply(proj2(proj2(stored_word s t _ _ _ _ (gas_address_eval s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi & _).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite frame_slot_offset in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp & os & fs & warm & Ptr & Al & Max & _).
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
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate)) _ D B (fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m (ev+n2w 112)%w)Mem)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(dispatch_writer_classes f Mut)as[Fee|Data].
+ pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx) Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq) Dom Byte _ _).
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
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & FloorH & _).
destruct(dispatch_allocated_copy s t h o Ms Ptr Max Run Good)
as(mid & last & Visit & Named & Tail & End & Top & Fit & G & Dom & Byte & Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h (heap_next h(n2w 24)) 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ptr Top (aligned_heap_next _ _) ltac:(lia) (G journal_key ltac:(discriminate)) _ Dom Byte (fun a Bound _=>Words a (or_introl Bound)) _).
2:{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(mapped_preserved _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml (f_equal (@memory_globals _) End) (f_equal (@memaddrs _ _) End) (f_equal (@be _ _) End)).
set(top:=heap_next h(n2w 24))in *.
set(R:=add_interval owns h top).
assert(Expanded:runtime_tables_owning mid bs tx msg fence first R).
{ refine(reserved_tables_across_fresh_region s mid bs tx msg fence first h top owns _ _ (proj1(proj1(proj1(proj1 Prior)))) Ptr Top (aligned_heap_next _ _) ltac:(lia)
(G (strlit "bs") ltac:(discriminate)) (G (strlit "ts") ltac:(discriminate)) Dom Byte (fun a Bound=>Words a(or_introl Bound))).
intros b len [Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_ & Cat) & Sep) & Rest) & Extra);exact(conj(conj(conj(conj Expanded Cat) Sep)Rest)Extra). }
assert(Copied:copied_warm_header mid ev msg).
{ exact(allocated_warm_header s mid ev msg bs tx fence first h owns (proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached dispatch_copy_rest mid site x ->dispatch_buffer_site site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid dispatch_copy_rest (fun _=>false) dispatch_buffer_site (or_introl Region) To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans) mid o last (reached_root _ _) Stage Tail Good)
as((((Rt & Cat) & Sep) & Rest) & Extra).
exact(conj(conj(conj(conj(runtime_table_restriction last bs tx msg fence first R owns (fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:preserves_phrase dispatch_body en P dispatch_body).
{ refine(Check owns en dispatch_body copy_leaf dispatch_outer_site Region (reached_root _ _) _ _ (proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z (reached_root _ _) Initial Exec);destruct r;exact Flow || contradiction.
Qed.
End Dispatch.
End Qz35b1.

Module Qz35b2.
Import Qz35b0 Qz35af Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3310 Qz330f Qz3307 Qzd0e Qz621 Qze3 Qz31e Qz8c Qzde Qzd4 Qzddd Qze50.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
Qz81.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow (((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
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
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns (proj1 Gr) Region Ptr Top
(N.le_refl _) _ _ D B _ LogBefore _ Fee St);try (rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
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
End Qz35b2.

Module Qz35b3.
Import Qz4f.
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

Import Qz1787 Qz1e5d Qz158 Qz1844.
Import pan_commonProps.
Import Qz1e5f Qz1e5e.
Import Qz1e64 Qz1e63 Qzeff Qz10e4 Qz1390.

Import HostMemory.
Import Qz3312 Qz35ad.
Theorem mark_keeps_untouched (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
untouched_storage s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
untouched_storage t tx fence.
Proof.
intros R Member Different Slot M T K V Run ((tab & TxName & (Dom & Field) & Root & Below & End) & Next) Preserve.
split.
- refine(mark_keeps_storage s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as <-.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.

unfold gas_cell.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz35b3.

Module Qz35b4.
Import Qz3.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.

Import Qz16ea Qz1837 Qzc0c Qz184 Qzd60 Qz35ad Qz35ae Qz1e5d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3312 Qz35b3 Qzf79 Qz1f17 Qz18 Qze1 Qze3 Qz1 Qz378 Qz6a4.
Theorem mark_keeps_rollback (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns tx 72 ->owns log journal_bytes ->
owner_journal s tx log ->untouched_storage s tx fence ->
owner_journal t tx log /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp & _ & fresh & _ & H & Al & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _ & _ & _ & Bounds).
destruct(setter_layout_globals s t hp ret M H Al Max Run)as(_ & (top & Last & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns in_block row dst key value ret
Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(mark_keeps_untouched s t bs tx msg fence first owns in_block row dst key value ret
Group Member _ Slot M T K V Run St (Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))
by(rewrite(set_journal_globals s t _ (proj1 M) Run _ (or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_ & _ & Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(Keep log journal_bytes _ Log).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c s t tx log hp n top n H Count (N.le_refl _) Old Last (proj1 Grow) Next D B _ Cells _).
* intros off r I Field Ready b len x Seg In.
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j r hp
Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready) M T K V Run b len x Seg In).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & prevKey & val & Cell & K0 & V0 & off & I & Dom & Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz35b4.

Module Qz35b5.
Import Qze99.
Import Qz3.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.

Import Qz16ea Qz1837 Qzc0c Qz184 Qzd60 Qz35ad Qz35ae Qz1e5d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3312 Qz35b3 Qzf79 Qz1f17 Qz18 Qze1 Qze3 Qz1 Qz378 Qz6a4.

Import Qz2482 Qz35b4 Qz2480 Qz662 Qzefe Qz1829 Qz1321 Qz3055 Qz1342 Qzc06 Qz1787 Qz6aa.

Definition mark_query (s:S)(side:option bool)row dst key (owns:word 64->N->Prop):=
match side with
| None => True
| Some block => (block=true ->row=account_index_table) /\
(query_tx_key s dst key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a)))
end.
Theorem mark_fee_links (s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns bs 80 ->owns fence(w2n first-w2n fence) ->mark_query s in_block row dst key owns ->
owns tx 72 ->owns log journal_bytes ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log (Links & J) St.
destruct(mark_keeps_rollback s t bs tx msg fence first owns log in_block row dst key value ret
Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt & Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only & Q).
destruct block;[exact(payment_runtime_set_by s t bs tx msg fence first owns true row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|
exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(row_binding_member s msg _ _ row Warm Member)as(pre & r & post & WarmEq & ((_ & Dptr) & _)).
cbn[mark_holder]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a [B|[T|[Msg|(q & b & len & Iq & Seg & Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold contained_word in *;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(reusable_set_segment s t hp r key value ret (proj1(proj1 Gr r It)) H Max M ArgD Key Val Run b len a
Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
destruct(setter_layout_globals s t hp ret M H A Max Run)as(Names & (top & Pt & At & Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(payment_cold_growth s t bs tx msg fence first hp top old fresh warm owns L Cold Pt (proj1 Grow)
_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End Qz35b5.

Module Qz35b6.
Import alignment.
Import Qz3318 Qz35b5 Qz35b0 Qz35ad Qz34f2 Qz1e12 Qzdcb Qzd5e Qzd57 Qz662 Qzdef.
Import Qz1e1a Qz870 Qz3e4.
Import Qz8b1 Qz3d2 Qzaa2 Qz1e10 Qz1e1d Qz1e24 Qz1d30 Qz1d31 Qz1d34 Qz3317 Qz1d33 Qz621 Qzaa3 Qz1e09 Qze2a Qz1e19.
Import Qz3316.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz1e13 Qz1e0f Qz3313.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal (s t:S) side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s (mark_holder side bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
mark_query s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q (Seed & Fee & St) Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed))) Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz81.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow (proj1 Seed))as Post.
destruct Seed as(Seed & Saved);destruct KeyAt as(bs0 & Bs0 & Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
set(key:=block_key_address bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(mark_journal call z (Some false) (Build_record_table 40 52 56 8) dst key (n2w 1) v Sub
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(cbn;tauto) Slot Mx Dst Key Val Eval _ (conj Seed Saved) Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->mapped x ->
(field=Qz873.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow (Seed & Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key & Named & Query).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & First & End & Bs & Ts & _).
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(mark_journal call z (Some false) (Build_record_table 8 20 24 32) dst key (n2w 1) v Sub
ltac:(now left) ltac:(now left) Slot M D K V Eval _ (conj Seed Saved) Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(mark_journal call z (Some true) account_index_table dst key (n2w 1) v Sub
ltac:(apply in_or_app;right;now left) I Slot M D K V Eval _ (conj Seed Saved) Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Qz35b6.

Module Qz35b7.
Import Qz35b0 Qz35af Qzdcb Qz1ba.
Import Qz35b6.
Import Qz1e1a Qz870 Qz3e4.
Import Qz8b1 Qz3d2 Qzaa2 Qz1e10 Qz1e1d Qz1e24 Qz1d30 Qz1d31 Qz1d34 Qz3317 Qz1d33 Qz621 Qzaa3 Qz1e09 Qze2a Qz1e19.
Import Qz3316.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz1e13 Qz1e0f Qz3313.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem warm_phase_journal (en u z:S) q args p ls rt o lower:
mapped en ->frame_record ev ->dispatch_phase msg addresses ev en owns q (strlit "warm_address") u ->
(forall b len,base b len ->owns b len) ->
dispatch_data_writer (strlit "warm_address")=true ->calls_here q (strlit "warm_address") args ->
reached dispatch_body en q u ->Qz81.entry_call u(strlit "warm_address")args p ls rt ->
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
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal (@globals _ _) Same) (f_equal (@memaddrs _ _)Same) (f_equal (@be _ _)Same)
(fun a _ _=>f_equal (fun m=>m a)(f_equal (@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:ordinary_warm_target s msg dst).
{ assert(EvMid:active_child mid ev).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev Path));exact Active. }
exact(copied_warm_target_before_set mid u s q ev msg dst (proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _ (path_mapped _ _ _ _ M V) Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None (Build_record_table 152 20 24 4) dst key (n2w 1) ret Sub ltac:(now left) I (proj1 Target) Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec (proj1 Old) Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(allocated_message_query key top addresses Al Size)].
Qed.
End Storage.
End Qz35b7.

Module Qz35b8.
Import Qz35b0 Qz35af Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3310 Qz2d13 Qz330f Qz3307 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz81.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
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
destruct Prior as(((Gr & Ix) & (Cold & Cache) & Fields) & Fee & St).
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
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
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
End Qz35b8.

Module Qz35b9.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.

Import Qz16ea Qz1837 Qzc0c Qz184 Qzd60 Qz35ad Qz35ae Qz1e5d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_scratch (e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key (Links & OldJournal) St.
pose proof Group as(h & _ & fresh & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & Tr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_links_window e site bs tx msg fence first hp top owns key 64 low
Group H Last Grow ltac:(right;split;lia) (or_introl Owned) Bs Ts D B Start (or_intror Prefix) Keep Links).

- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & Width & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & _ & (Dom & _) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
key 64 b len Owned Seg)as Away.
pose proof(runtime_tx_row_owned e bs tx msg fence first owns hp spec r Group H Tin Slot (proj1 T)
(n2w 88) (w2n bs+80-88) b len Prefix Seg)as LowGap.
unfold segment_apart in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold contained_word in In;unfold segment_apart in Away;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & k & val & Cell & K & V & off & I & Dom & Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz35b9.

Module Qz35ba.
Import Qz35b0 Qz35b9 Qzdcb Qz1ba Qz35b8 Qz331a Qz165b Qzcee Qzdef.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8c5 Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Definition journal_read_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz81.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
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
destruct Seed as(Seed & Fee & St).
pose proof(proj1(proj1(proj1 Seed)))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BSKey KeyLog
_ _ (proj1(proj1(proj1 Seed))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End Qz35ba.

Module Qz35bb.
Import Qz35b0 Qz35b9 Qzdcb Qz1ba Qz35b8 Qz331a Qz165b Qzcee Qzdef.
Import Qz3b4 Qz55 Qz6b4 Qz60f.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Import Qz1e63 Qz1e68 Qz1e5e Qzc08 Qzc06.
Local Opaque evaluate guest_table guestAst.

Import Qz2e0e Qz1e68 Qz1e73 Qz2e0f.

Import Qz3310 Qz330e Qz3303 Qz1c54 Qz16af Qz17ef Qzdf7 Qz621 Qz1d48 Qzd08 Qz8af Qz36d Qzde Qz4f Qz2e2f Qz1e63 Qz4a Qz1631.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(block_key_address bs).
Hypothesis KeyLog:w2n(block_key_address bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+journal_bytes<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after ev ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth dispatch_body en ->reached dispatch_body en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->launch_flow r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root (Rec & _ & rec0 & Cur & Ahead) At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr & Ix) & (Cold & Cache) & (Q & Link & Src & Dst)) & Fee & St).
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
2:{ destruct(returning_marked_heap_floor after_block_read s t (w2n h) v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Top;rewrite Top in Hn;injection Hn as <-.
assert(Check:List.forallb(Qz17c.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns (block_key_address bs) (w2n w)
Le BSKey KeyLog _ Prefix (proj1 Gr) Ptr Top (proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) Dom Byte (fun a Lw Hi _=>Keep a Lw Hi) LogBefore
(run_keeps_key _ _ (proj1 Check)(after_block_read,s) Code (proj2 Check) _ _ Run) Fee St).
apply Sub;left;left;apply active_key_region. }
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
End Qz35bb.

Module Qz35bc.
Import Qz332b Qz35b0 Qz35b1 Qz35b2 Qz35b7 Qz35b8 Qz35b6 Qz35ba Qz35bb Qzd52.
Import Qz1e1b Qzaa3.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3319 Qz1d2f.
Import Qz331a Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz330d Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz330b Qz3328 Qz3302 Qz3218.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (Qz3305.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet) msg fence first owns /\index_message_separation s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,add_interval
(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal (after:S) frame:=
forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz81.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k (after depth:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->active_child after frame ->mapped depth ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->

w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order (_ & Plain) Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 M);
apply(scalar_frame_access depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:active_child call frame).
{ unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare depth site x (proj1 M)depth_keeps_active Visit));exact Ev. }
unfold depth_helper in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(dispatch_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(entry_reached depth_prepare depth site x _ args dispatch_body ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur (proj1 Data0))as(Recipient & Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o (path_mapped _ _ _ _ M Entry) Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re (proj1 I)) _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> & _)|(k0 & t0 & m0 & -> & _)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,add_interval (message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->R b len)
by(intros b len O;exact(Inc b len (Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+ exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r (path_mapped _ _ _ _ M Entry) (Order call Entry) RegionR V H E Run Valid Init).
+ pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(entry_reached depth_prepare depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf) Writer NotCopy Other H E Run Valid Bound
(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Sub)) Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower process_child_tail after p sub Decls Begin Origin (reached_trans _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub) Rec CoverR Early TxEnd
(conj _ _))).
* intros d res last Inside Exec Flow0 Budget Start.
pose proof(entry_reached dispatch_body call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(reached_trans _ _ _ _ _ _ FromCall Inside) CoverR BA AF AB BT Exec Flow0 Budget Start).
* intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA (or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_intror eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qz873.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qz873.transaction_reads
Mc Cur Rec (proj1(proj2(proj2(proj2(proj1 Data0))))) Recipient Phase CoverR Writer Other H V E Inside (or_introl eq_refl)) Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(declaration_domain guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0 (reached_trans _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ M Leaf)) Writer E Inside).
Qed.

End Tail.
End Qz35bc.

Module Qz35bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3307 Qz330f Qz330e Qz3218 Qz3302 Qz3305 Qz4f.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3310 Qz1d4f Qz1d1b Qz1d6e Qzab0 Qz889 Qz318.
Local Example delegation_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop (call head:S) written:
mapped call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
reached deleg_body call authorizations_loop head ->
heap_ptr_at call written ->written_frame call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation head msg) ->Data head.
Proof.
intros M Rec Region Path H (Names & Dom & Byte & (hp & h & P & Q & Le) & Keep)
((Gr & Ix) & (Cold & Cache) & Fields) Scan.
pose proof(proj1(proj1 Scan))as(top & os & fs & wm & Ptr & A & Max & _).
unfold heap_ptr_at in H,P,Q;rewrite H in P;injection P as <-.
unfold heap_ptr_at in Ptr;rewrite Ptr in Q;injection Q as <-.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A (conj Le Max) ltac:(lia) ltac:(lia) ltac:(lia) World _ Dom Byte _ Cold Cache).
+ intros k [-> | ->];apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
- refine(transfer_fields_message_write call head bs tx msg fence first addresses written top 48 ev owns (proj1 Gr) Region
H Ptr Le ltac:(lia) ltac:(lia) ltac:(lia) Dom Byte _ _ _ Fields).
+ apply Names;cbn;tauto.
+ intros a Low _;apply Keep;now left.
+ unfold gas_cell;apply Keep;right.
destruct Rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite frame_slot_offset by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End Qz35bd.

Module Qz35be.
Import Qz670.
Import Qz55 Qzde Qz870.
Import Qzd65 Qz8b7 Qz1620 Qz8af Qzf0d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz873 Qz1e1b Qz1e23 Qz10d5 Qz8d7 Qzd4 Qz17c Qz4e8 Qz1e19 Qz1e1a Qz1e18 Qz618 Qz1d48 Qz1e1e Qz1e20 Qzaa3 Qzaa2 Qz1d32 Qz1d31 Qz1e24 Qz870 Qzdc0 Qz450 Qz150a Qzd62 Qz3e4 Qz44f Qze50 Qz8b1 Qz23 Qz31b Qz170b Qze28 Qz473 Qz18 Qz36d Qz1d47 Qz1e16 Qz1e1d Qz1e0f Qz1e13 Qz1d34 Qz1e17 Qz1e10 Qz1d30 Qz1e14 Qz1e15 Qz2ac Qz5d5 Qz3d2 Qz621 Qz1fe6 Qz1e2b Qz31e Qz81 Qz8b8 Qz1e21 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qz5 Qz1e Qz8f2 Qz173 Qz1631 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=add_interval(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
opened_child_layout after frame ->reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body call ->
active_child call frame ->gas_cell call frame 112=Word msg ->ordinary_recipient_cells call msg bs ->
gas_cell call frame 168=Word w ->ordinary_warm_target call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(dispatch_body,call))) ->scan call ->
(forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->Qz81.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a) /\
forall gate,reached dispatch_body call dispatch_alloc gate ->dispatch_warm_header gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall (FieldCall & HeadCall) MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access call frame _ Mc (proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
dispatch_data_writer name=true ->name<>strlit "memcpy" ->dispatch_outer_site q name=true ->
calls_here q name xs ->reached dispatch_body call q u ->Qz81.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->finish_or_error r ->active_child sub frame ->
scan sub ->scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(entry_reached dispatch_body call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in *;cbn[set_locals dec_clock set_clock clock]in *;lia. }
pose proof(initialized_bitmap_arenas start u q xs lower M (declaration_base _ _ _ D) U P H Seen TimeU)as Arena.
exact(bitmap_registered_scan u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) Arena En Ex Out Reg (or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo). }
pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
pose proof(entry_reached q u q u name xs p loc sh (reached_root _ _) H En)as Called.
refine(dispatch_account_scan u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen) W NoCopy OtherName H En Ex Out ltac:(lia) Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ V(reached_trans _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib & Nw & Bound).
destruct(proj1(proj1 Gw))as(hp & os & fs & ws0 & Ptr & Al & Max & BsRoom & TxRoom & FenceRoom & MsgRoom & FirstRoom & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
exact(ordinary_witness_scan input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(reached_trans _ _ _ _ _ _ Root Rel) Nw Bound Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(reached_trans _ _ _ _ _ _ Called It)as FromCall.
pose proof(reached_trans _ _ _ _ _ _ V FromCall)as Nested.
pose proof(entry_reached dispatch_body call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_storage_key_scan a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia) Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet & SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_ <-].
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(ordinary_dispatch_code_set start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(reached_trans _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet _ a D Origin After) Ec R Good Gr). }
assert(ColdOrWarm:((tab=Qz873.transaction_reads \/tab=block_reads) /\dispatch_low_address a bs) \/
tab=warm_addresses \/~dispatch_low_address a bs).
{ destruct(classic(dispatch_low_address a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable & Low)|Rest].
{ subst inner g;destruct Hc as[_ <-].
exact(ordinary_dispatch_address_set a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global Nested)) ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(outer_dispatch_cold q name xs W Outer H).
exact(dispatch_warm_set_caller u a name xs p loc sh (proj1(path_mapped _ _ _ _ Mc V)) W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=Qz873.transaction_reads \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:recipient_call_mark q=true).
{ pose proof(ordinary_creation_read_excluded call u frame msg bs q name xs (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H)as Cold.
change(plain_dispatch_read q=false)in Cold;unfold dispatch_outer_site in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(recipient_call_mark q);auto;discriminate. }
apply Away;subst inner;exact(primary_dispatch_read_key call u a frame msg bs q name xs p loc sh _ (proj1 Mc) Active
(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl) L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(scalar_frame_access call frame 112 Mc (proj1 Layout) ltac:(lia) eq_refl).
assert(Keep:forall a,warm_header_address frame msg w a ->memory gate a=memory call a).
{ refine(proj2(allocation_scan_prefix call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) fence first owns Mc Active (proj1 Layout) Cells Ext ltac:(lia) _ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen (Gr & Words) Equery RunQ FlowQ.
unfold allocation_query_site in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(ordinary_creation_read_excluded call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(dispatch_recipient_call_key call us frame msg bs qs fn argv (proj1 Mc) Active Dom L AtCall Seen HereQ Primary)as(ptr & NamedQ & LoQ & HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(entry_reached dispatch_body call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:active_child (set_locals l1(dec_clock us))frame).
{ unfold active_child;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mc) dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(registered_scan_same_data us (set_locals l1(dec_clock us)) bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto) Gr). }
destruct(recipient_writer_site qs fn argv Primary HereQ)as(WQ & NoCopyQ & OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(recipient_call_shape qs fn argv Primary HereQ)as(NameQ & ->).
destruct(passed_read_key us fn b1 l1 sh1 ptr (strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_ & KeyQ).
assert(SlotQ:gas_cell (set_locals l1(dec_clock us))msg 152=Word w).
{ unfold gas_cell;change(memory us (msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq & osq & fsq & wsq & _ & _ & MaxQ & BsEnd & TxEnd & FenceEnd & MsgEnd & QEnd & _).
pose proof(block_key_above_record bs ltac:(lia))as KeyStart.
assert(Frames:forall a,warm_header_address frame msg w a ->memory t1 a=memory us a).
{ refine(primary_query_headers input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(reached_trans _ _ _ _ _ _ Global Inside) Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout) SlotQ ltac:(lia) Ext Sponge PlBs ltac:(lia) BoArr FloorBound ltac:(lia) BufEnd
Pl Bo KeyBo KeyArr ltac:(lia) U P _ _ _ RunQ FlowQ ltac:(lia) SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet inner0 u1 D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read u1 pl D Origin
(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))) NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(ordinary_witness_scratch_cap start after depth u1 frame (proj1 M)
(reached_trans _ _ _ _ _ _ Root To) Eq Layout (reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold ordinary_warm_target,gas_cell in *;split;[|split];
rewrite Keep by(unfold warm_header_address;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F) bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr ->
runtime_tables_owning s bs tx msg fence first
(add_interval(fun b len=>base b len \/ (b=bo /\len=receipt_region_size bo arr)) packet stop).
Proof.
intros(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & Bs & Ts & Bl & Tr & Wa & (Gr & Distinct) & ND & Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready & Avoid);split;[exact Ready|].
intros b len c l [[Base | (-> & ->)]|(-> & ->)] Seg.
+ exact(Avoid _ _ _ _ (Sub _ _ Base) Seg).
+ destruct(Avoid _ _ _ _ Big Seg);unfold receipt_region_size,segment_apart in *;[left|right];lia.
+ exact(Avoid _ _ _ _ Pack Seg).
- intros b len [[Base | (-> & ->)]|(-> & ->)].
+ exact(Bounds _ _ (Sub _ _ Base)).
+ pose proof(Bounds _ _ Big);unfold receipt_region_size in *;lia.
+ exact(Bounds _ _ Pack).
Qed.
End Qz35be.

Module Qz35bf.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz332b Qze50.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3319 Qz1d2f.
Import Qz331a Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz330d Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz330b Qz3328 Qz3302 Qz3218.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites (after:S) (frame:word 64):=
(forall depth,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
~(exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,calls_here site (strlit "set_delegation") args ->
reached depth_prepare depth site x ->Qz81.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->
Data frame y /\forall w,gas_cell after frame 168=Word w ->ordinary_warm_target after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,authorization_header_address frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k (after last:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(block_key_address bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(block_key_address bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after frame ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns (block_key_address bs)(receipt_region_size (block_key_address bs) arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->frame_record frame ->gas_cell after frame 112=Word msg ->
message_warm_handle after frame msg ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->w2n stop<=scratchStart ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link (w & Ev & Slot & Handle) Recipient (w' & Target & Floor & Msg & Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as <-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:active_child depth frame)by(unfold active_child;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);
apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:gas_cell depth frame 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Facts:ordinary_recipient_cells en msg bs /\gas_cell en frame 168=Word w /\ordinary_warm_target en msg w).
{ refine(dispatch_seed_from_delegation depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold gas_cell;rewrite Mem;exact Slot) _ Floor ltac:(lia) _ Entry).
- destruct Recipient as(ptr & Low & High & Src & Dest);exists ptr;unfold gas_cell in *;rewrite Mem;auto.
- unfold ordinary_warm_target,gas_cell in *;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(delegation_entry_memory depth x q args (proj1 Md)Visit Here) Same)as Copy.
pose proof(entry_reached depth_prepare depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,gas_cell depth msg 8=Word te /\gas_cell depth te 152=Word(n2w 0)).
{ intros(te & Env & Zero).
pose proof(empty_depth_no_delegation depth x frame msg te q (proj1 Md) Cur
(scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl) DepthLink Env Zero Visit)as Bad.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in *.
assert(Ac:active_child c frame)by(unfold active_child;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite (f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M (f_equal snd Copy) (reached_domain _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit) _ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia) Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0 & Slot0 & Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables & Cat) & Sep).
pose proof Tables as(hp & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & _).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia) BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite <-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia) ltac:(lia) Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init)))) Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep)) gate AtGate).
Qed.
End Tail.
End Qz35bf.

Module Qz35c0.
Import Qz35ac Qz35af Qz35b0 Qz35bc Qz1ba Qzd52.
Import Qz35bd Qz35bf Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149 Qz54.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz332b Qze50.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3319 Qz1d2f.
Import Qz331a Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz330d Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz330b Qz3328 Qz3302 Qz3218.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1e.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop (after:S) frame:
mapped start ->reached Qz1e.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+journal_bytes<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active (Live & Fee & Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_count_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & CountKeep & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names & Dom & Byte & (hp & h & P & Q & Le) & Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns (proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
Qed.
End Tail.
End Qz35c0.

Module Qz35c1.
Import Qz35b0 Qz54.
Import lemmas.
Import Qz3310 Qz35af Qz34f2 Qz35ad Qzdcb Qz1ba Qzd52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaaf Qzd4 Qz3 Qz17c Qz4e8 Qze11 Qz1 Qz618 Qzdc0 Qz150a Qzd62 Qz3e4 Qz4a Qzde Qze50 Qz15bc Qz8b1 Qz170b Qz473 Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz1d2b Qz1d30 Qz2ac Qz3d2 Qze01 Qze45 Qzd78 Qz31e Qz81 Qz8b8 Qz479 Qz55 Qz170e Qz16af Qz1d2a Qz3b4 Qze3 Qzf0d Qz5 Qz1e Qz899 Qz159 Qz1c7 Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2d07 Qz3307 Qz330f Qz330e Qz3218 Qz3302 Qz3305 Qz4f.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+journal_bytes<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal (s t:S):
runtime_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp & old & fresh & warm & Ptr & _).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _) ltac:(now rewrite Gl) ltac:(now rewrite Gl) Dom Byte _ Bound ltac:(now rewrite Gl) Fee St).
intros;now rewrite (f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay (after depth finish handler:S) v:
runtime_tables_owning after bs tx msg fence first owns ->
fee_links tx log after ->untouched_storage after tx fence ->
reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->
mapped depth ->active_child depth ev ->frame_record ev ->handler_frame_cells ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(depth_prepare,depth)=(preparation_outcome true v,finish) ->
lower<=clock finish ->state_frame handler=state_frame finish ->
(forall site f args x body ls rt o y,depth_helper f=true ->calls_here site f args ->
reached depth_prepare depth site x ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->J call ->J y) ->

fee_links tx log handler /\untouched_storage handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq (reached_domain _ _ _ _ Hit)
(Qze50.reached_byte_order _ _ _ _ Hit) Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells (conj Data Seed) Own Run ltac:(simpl;auto) Cut Calls)as(F & Links & Stored).
refine(same_journal finish handler (proj1(proj1(proj1 F))) Own _ _ _ Links Stored).
- exact(f_equal memory_globals Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qz35c1.

Module Qz35c2.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.
Lemma fee_links_allocation {F}(e site:state 64 F)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
table_heap_frame e site hp top ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->fee_links tx log site.
Proof.
intros Group [H Last Al [Grow _] Bs Ts D B Keep] Below Key (Links & OldJournal).
pose proof Group as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
split.
- refine(payment_links_packet e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia)
(or_intror eq_refl) Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
unfold contained_word in In;apply Keep;lia.
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz35c2.

Module Qz35c3.
Import Qz22e9 Qz1e46.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz13cc Qzf3f Qzf40 Qzf3e Qzf41 Qze45 Qz36d Qz8b1 Qz5d5 Qzde Qz2b5 ProtectedGlobal Qz17c Qz64e Qz1 Qz1c6 Qz1e Qz18 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz55 Qz54 Qze3.
Open Scope N_scope.
Local Opaque evaluate.


Import Qz3302 Qz13ce Qz2e36.
Import Qz8b7 Qz3 Qz1e6f Qz167f Qz16f5 Qz1684 Qz473 Qz18 Qz2ac Qz123e Qz31e Qz81 Qz31b5 Qz3073 Qz2485 Qz15bf Qz5 Qz670 Qz159 Qz173 Qzf41 Qz22e7.
Open Scope N_scope.

Import alignment.

Import Qz2011 Qz1833 Qz182f Qz1683 Qz3ab Qz184b Qz1eda Qz32fd.


Import Qz33a9 Qz8f Qz1ba Qz332a Qz36e Qz2485.
Local Example restore_keeps_ev:
call_global_check (strlit "ev")(preserves_key (strlit "ev") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache (start h t:S) child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->
has_word h(strlit "prep_reservoir")bank ->
caller_table_links h ->creation_journal_bounds bs tx log bo arr floor ->
floored_live h bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds (prior & Live & Floor) Clear Eval Init.
destruct(returning_handler_error_word h t _ Eval)as(err & Err).
destruct(returning_handler_cleanup h t _ Eval)as(_ & EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl EndRun)as(u & Call & Rest).
pose proof(mapped_preserved _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet /\active_child u child /\locals u=locals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & value & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in *.
split.
- apply(process_exit_frame start z (set_locals (locals h) z) bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh (caller_table_links_frame h en eq_refl Links) Bounds (rollback_live_p_frame h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item (live_cache_same en h world item Cache eq_refl eq_refl eq_refl) Place b len Seg Up Late
count i hp r N Lt Slot H (reusable_ready_frame en h hp r eq_refl Ready) No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(active_child z child);unfold active_child.
rewrite(full_globals_sound (strlit "ev") _ (preserves_key_sound (strlit "ev") 9) _ restore_keeps_ev en z _ (proj1 Mh) Body).
exact Ev. }
destruct Both as((world & item & owns & bytes & Region & MsgGap & Owned & End & Work & Place &
(hp & Ptr & A & Cap & Low & Ready) & Gap & Apart & Tables) & Evu & Names).
assert(Keys:forall k,List.In k (map strlit ["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores (Check k I) u t _ (proj1 Mu) Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(cleanup_heap_word u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold has_word;rewrite Names;assumption. }
pose proof Tables as(top & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite frame_slot_offset in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame u t world bs lo hi (table_address item) Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+ exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame u t hp hp world item Ready (N.le_refl _) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a Reg Cell;pose proof(cache_regions_fit u hp world item Low Ready b len Reg)as Fit.
unfold contained_word in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite frame_slot_offset in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold segment_apart in MsgGap;lia.
+ split;[exact Gap|split;[exact Apart|]].
refine(runtime_message_field_frame u t bs tx msg fence first owns hp hp 48 ltac:(lia) ltac:(lia) ltac:(lia)
Tables Region Ptr Top A (conj(N.le_refl _)Cap) _ Dom Byte Keep).
intros k [-> | ->];apply Keys;cbn;tauto.
Qed.
End Qz35c3.

Module Qz35c4.
Import Qzd66.
Import Qz55.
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
Import Qzd65 Qz22e9 Qz8b7 Qzd4 Qz3 Qz60f Qz1e6f Qz1c6d Qz1952 Qz2e20 Qz150a Qzd62 Qz172e Qz44f Qz4a Qzde Qz2e31 Qz2e33 Qz172f Qz8c Qze50 Qz8b1 Qz23 Qzd52 Qz3de Qz473 Qz18 Qze89 Qz6b4 Qz2ac Qz5d5 Qz3d2 Qz673 Qzd5d Qz123e Qz3dc Qz12a1 Qze1 Qz31e Qz81 Qz2e2e Qz54 Qz2348 Qz3308 Qz3309 Qz1e68 Qz15bf Qz15c3 Qz18ba Qz1d2a Qz2e2f Qz2e30 Qz1b5b Qze3 Qz5 Qz670 Qz1e Qz159 Qzddd Qz1732 Qz173 Qz18b9 Qz1631 Qz22e7.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import Qz3305 Qz330d Qz3218 Qz165b Qz1e73 Qz1f0a Qzd65 Qzf0d Qz54.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.


Import Qz330e Qz1e5e Qz1e5d Qz19d1 Qz662 Qzd60 Qz1e63 Qz159 Qz4f.
Import alignment.
Import lemmas.


Import Qz2d36 Qz2d34 Qz2d35 Qz1d4f.

Lemma wrapper_tx_rows (s en after:S) bs tx msg fence first packet stop h owns:
message_tables_owning s bs tx msg fence first owns ->
cold_message_rows s bs tx fence ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->
tx_rows_ready after tx.
Proof.
intros (p & _ & _ & _ & H & _ & _ & _ & Tx & Fm & Mf & Fp & _) Cold
[Ptr Top _ [Mono _] _ _ Dom Byte Keep]
[Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as <-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as <-.
pose proof(tx_rows_of_cold s bs tx fence p Cold H ltac:(lia))as R.
pose proof(tx_rows_ready_low s en tx p stop R H Top Mono Dom Byte ltac:(lia) Keep)as Mid.
exact(tx_rows_ready_low en after tx stop stop Mid Top Th (N.le_refl _) D B ltac:(lia) K).
Qed.

Lemma loop_head_tx_rows (after call head:S) tx written:
tx_rows_ready after tx ->memory_globals call=memory_globals after ->
memaddrs call=memaddrs after ->be call=be after ->
heap_ptr_at call written ->w2n tx+72<=w2n written ->
written_frame call head written ->tx_rows_ready head tx.
Proof.
intros Rd Eq D B H Fit (_ & Dh & Bh & (hp & top & Hp & Ht & Le) & Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as <-.
assert(Ha:heap_ptr_at after written)by(unfold heap_ptr_at;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:tx_rows_ready call tx).
{ refine(tx_rows_ready_low after call tx written written Rd Ha H (N.le_refl _) D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(tx_rows_ready_low call head tx written top R H Ht Le Dh Bh Fit (fun a Bound=>Keep a(or_introl Bound))).
Qed.
End Qz35c4.

Module Qz35c5.
Import Qz21ab.
Import Qz107e Qz114a.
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

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3302 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.
Definition cache_below (s:S) cut:=
forall world item,live_cache s world item ->witness_storage_cache s cut world item.

Lemma cache_below_seed (s:S) cut:heap_ptr_at s cut ->cache_below s cut.
Proof.
intros H w i (h & Ptr & _ & _ & _ & Ready).
pose proof(heap_fold s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup (start s t:S) hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
lookup_kept s t bs tx msg other ->cache_below s cut ->
runtime_tables_owning s bs tx msg fence first other ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut /\creation_cache t bs pl rows n bo arr tx log buf msg fence first /\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world & item & Gaps & Place & Live & Journal & Group)
(u & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(witness_cache_word_frame s t cut cut world item Old (N.le_refl _) Dom Byte W (fun a _=>Mem a))as NewCut.
assert(New:live_cache t world item).
{ pose proof Live as(_ & _ & _ & _ & Low & _).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(witness_cache_word_frame s t cut top world item Old ltac:(lia) Dom Byte W (fun a _=>Mem a)))))). }
assert(P:cache_placed t world bs).
{ destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Limit & _).
destruct Old as(_ & (_ & Slot) & Size & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X).
{ intros X RT.
pose proof(join_reservations s bs tx msg fence first other X More RT)as Both.
pose proof(runtime_read_transport s t bs tx msg fence first other _ hp top Both (fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(runtime_table_restriction t bs tx msg fence first _ X (fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+ exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+ exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qz35c5.

Module Qz35c6.
Import Qz10e4.
Import Qz21ab.
Import Qz107e Qz114a.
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

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3302 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.

Import Qz35c5 Qz330f.
(* A cache may be mutated later in execution. During authorization, keeping
   the storage table's placement words is enough to retain its old bound. *)
Lemma cache_below_instance (s t:S)cut world item:
cache_below s cut ->live_cache s world item ->live_cache t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
destruct New as(_ & _ & _ & _ & _ & W & Slot & B & Room & Base & Width & Stride & Min & K & N & O & _ & Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.

Lemma cache_below_header (s t:S) cut world item bs:
cache_below s cut ->live_cache s world item ->cache_placed s world bs ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_below t cut.
Proof.
intros Low Old (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Span & _) G Keep w i New.
pose proof Old as(h & _ & _ & _ & _ & Key & (_ & Field) & _ & Room & Ready).
pose proof New as(top & _ & _ & _ & _ & Key' & (_ & Field') & _ & _ & Ready').
rewrite G,Key in Key';injection Key' as <-.
unfold gas_cell in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->read_table_word t (table_address item) j=read_table_word s (table_address item) j).
{ intros j J;unfold read_table_word,gas_cell;rewrite Keep;[reflexivity| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite <-(read_reusable_instance t top i (fresh_instance_is_reusable t top i Ready')),<-Addr.
rewrite <-(read_reusable_instance s h item (fresh_instance_is_reusable s h item Ready))at 2.
unfold read_table_instance;repeat rewrite Word by lia;reflexivity. }
subst i;exact(cache_below_instance s t cut world item Low Old New world item New).
Qed.
End Qz35c6.

Module Qz35c7.
Import Qz10e4.
Import Qz21ab.
Import Qz107e Qz114a.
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

Import Qz31e2 Qz3076 Qz3055 Qz1342 Qz15bf Qz22e7 Qzd5a Qz1f45.
Import Qz31e3 Qz31e0.
Import Qz1c74 Qz32ba Qz8b7 Qzd65 Qz1386.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzc08 Qz1432 Qz1c09 Qz1f0a Qz3218 Qz3302 Qz20d6 Qz1f38 Qz11ce Qz3242 Qzc0d.
Import Parameters.


Import Qz33c4 Qz2d24 Qz182f Qz1659.

Import Qz35c5 Qz330f.

Import Qz35c6 Qz1e20 Qz1d2a Qz44f Qzd2a Qz1631 Qz11c8 Qz1d4f Qz1d6e Qzab0 Qz889 Qz318 Qz17c Qz18 Qz479 Qz55 Qze50.

Definition auth_band (start:S) (bs a:word 64):=
w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\digit_workspace_before start a /\input_nibble_order start a.

Lemma auth_band_cases (start:S) bs pl bo frame msg tab a:
(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a ->
(wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")outside_state_init deleg_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound (start after call head u:S) q ls bs arr tx msg fence first packet written:
mapped call ->memory_globals call=memory_globals after ->
heap_ptr_at call written ->written_frame call head written ->w2n bs<=w2n written ->
reached deleg_body call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H (_ & _ & _ & _ & Words) Bound Path
(world & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live & _) Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:heap_ptr_at after written)by(unfold heap_ptr_at in *;now rewrite <-G).
refine(cache_below_header after _ written world item bs (cache_below_seed _ _ Ptr) Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 M) auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+ rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+ destruct Work as(Front & _ & (digits & Hp & Early) & nib & Nib & NibEarly).
split;[exact Hi|split;[lia|split]].
* intros d Hd;unfold heap_ptr_at in Hp,Hd;rewrite Hp in Hd;injection Hd as <-;lia.
* intros k K;rewrite Nib in K;injection K as <-;lia.
Qed.
End Qz35c7.

Module Qz35c8.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3310 Qz330f Qz3307 Qzde Qz4e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz1432 Qz171c Qzf0d Qze97 Qzc0c Qzd65 Qz670 Qze99 Qz2d15.
Section LoopRegions.
Context (start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv (s:S):=layout s /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.
(* The address reservation used by the eventual transfer stays fixed.
   The runtime group may reserve another temporary key during a read. *)
Definition reserved_loop_live u:=Inv u /\Data u.

Theorem reserve_loop (s:S) fresh:
reserved_loop_live s ->runtime_tables_owning s bs tx msg fence first fresh ->
(authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros (((hp & a0 & b0 & X & H & A & Cap & Pair & Bound & Pre & Cov & RC & Idx) &
((RT & Cat) & Sep) & Tb & Wt) & _ & Rest) New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _).
unfold heap_ptr_at in Ptr,H';rewrite Ptr in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma reserved_loop_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B (A & C);split.
- destruct A as(L & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s /\Data s.
Proof.
intros ((L & Rest) & Dat);exact(conj(conj(authorization_layout_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qz35c8.

Module Qz35c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Import Qzab0 Qz1d6e.
Import Qz1715 Qz1010.
Import Base.
Import words alignment.
Import lemmas.
Import Qz1 Qz1019 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz81 Qze1.
Import Qz1d6e Qze0 Qz144e Qz1d8d Qz173 Qz31e Qz1715.
Import Qz1d8e Qz40 Qz1c Qz19d2 Qz493 Qz2d2 Qz1262 Qz3 Qz18 Qz2ac Qz5 Qz4a Qz54 Qz1bdf Qz1be0 Qz662 Qz670.
Import SourceSemantics Parameters.
Import Qz319 Qz1646 Qz2db Qz3ae Qz7c1 Qz5be Qz3ac Qz3ab Qz333.
Import Qz31b Qz1e Qz609 Qz332 Qz454 Qz197 Qz2f2 Qz318 Qz150a Qz8b8 Qze3 Qz4f Qz159.
Import Qz1d6f Qz1d8f.
Open Scope N_scope.

Import Qz2d0a.
Definition outside_capture f:=writer_nowarm f &&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma outside_capture_cases f:outside_capture f=true ->
writer_nowarm f=true /\f<>strlit "validate_authorization_checks".
Proof.
unfold outside_capture;intros W;apply andb_prop in W as(A & N);split;[exact A|intros ->;discriminate N].
Qed.






Import Qz2d0d Qz2d0c Qz1e56.
End Qz35c9.

Module Qz35ca.
Import Qz35c9.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3310 Qz330f Qz3307 Qzde Qz4e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u /\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma loop_live_same s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B (A & C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M (f_equal snd E) D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import Qz2d0a Qz2d0d Qz1d8f Qz32a Qz18b6.





End loop.
End Qz35ca.

Module Qz35cb.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.

Import Qz2d34 Qz2d48 Qz3312 Qzf79 Qz1eda Qz1e5f Qzc09.
Open Scope N_scope.
Theorem loop_mark_rows {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(mark_schedule in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell s(mark_holder in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
tx_rows_ready s tx ->(forall off,off=16 \/off=48 ->gas_cell t tx off=gas_cell s tx off) ->
tx_rows_ready t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq & Hq & Rd)SlotK.
pose proof RT as(h1 & os & fs & ws & Ptr & Al1 & Cap1 & _).
pose proof(Qz1eda.warm_heap_unique _ hq h1 Hq Ptr)as E0;subst hq.
destruct(setter_layout_globals _ t h1 ret M Ptr Al1 Cap1 Run)as(_ & (top & Ht & At & Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept & Sk & Ready).
destruct(tx_row_specs off Hoff)as(spec & Tin & Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j & Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:gas_cell s tx(record_offset spec)=Word(table_address kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(instance_grow_floor t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(mark_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp
(fresh_instance_is_reusable s h1 kept Ready)M T Kk V Run).
Qed.

Lemma loop_rows_same {F}(s t:state 64 F)tx:
tx_rows_ready s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->tx_rows_ready t tx.
Proof.
intros(h & H & Rd0)Me Ge Dm Bm.
exists h;split;[unfold heap_ptr_at;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r & Sl & Ry).
exists r;split;[unfold gas_cell;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End Qz35cb.

Module Qz35cc.
Import Qz34f2 Qz35ad Qz35af Qz35c1 Qzd52 Qz1ba Qz8f2.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz1218 Qzf31 Qz479 Qz616 Qz56.
Import Qz35c8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3310 Qz2d13 Qz330f Qz3307 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check (strlit "ws")(preserves_key (strlit "ws") 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz35ca Qz1d1d Qz1e30 Qz1d1b Qz1d4c Qz1e2f.
Definition loop_readers:=map strlit ["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check account_atom account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback (bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
fee_links tx log u /\untouched_storage u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(function_body guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,account_call_site q g ->g<>strlit "acct_empty" ->
reached body call q u ->calls_here q g xs ->Qz81.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Local Definition reader_plan (b:prog 64):=invariant_check (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) b.
Lemma getter_plan: reader_plan(function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k (call z:S) body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial (Witness & Calls).
set(Live:=fun s=>P s /\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm ((Init0 & Rows0) & Trk);split.
2:{ intros First;destruct(Trk First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Init0)))) Region E Dm Bm Fee St). }
split;[|exact(loop_rows_same s t tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,account_atom q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->launch_flow o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+ apply account_witness_site_exact in A;subst a;destruct(Witness u o t At Run Out Time (proj1 Prior))as(Post & TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+ destruct(dispatch_set_site_exact a A)as[tab ->].
destruct(dispatch_set_exit tab u t o (proj1(path_mapped _ _ _ _ (M:mapped call) At)) Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
refine(Same fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl _).
destruct(Calls (dispatch_set_call tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl))) ltac:(discriminate) At (conj eq_refl eq_refl) En SetRun I Time
(proj1(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior)))as(Post & Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u (set_locals ll(dec_clock u)) Mu eq_refl eq_refl eq_refl Prior) I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->calls_here q g xs ->
Qz81.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t (or_introl Good) Other At H En Run Out Time (proj1 Prior))as(Post & Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _ (M:mapped call) At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root (entry_reached body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior & Track0).
destruct Prior as(((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0).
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
2:{ intros First;destruct(Track0 First)as(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns (proj1 Gr) Region Ptr Top
(proj1 Grow) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ empty_count sub t _ (proj1 Mu) Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation t msg).
{ exact(registered_scan_handler_field sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-.
exact(tx_rows_ready_low sub t tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub t written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(empty_account_high input ctxt s0 k sub t a v D Reach High Run).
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
}
assert(Plan:preserves_phrase body call Live body).
{ refine(mapped_invariant_check body call Live (fun q=>account_atom q ||pure_statement q) (phrase_tree_check account_atom account_leaf 8) body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(reached_return_time _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia) Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & B & _).
exact(Same s t Ms (arithmetic_read_only_sound no_reads no_reads_sound a Good s t o (proj1 Ms)Run) Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(entry_reached body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(reached_return_time _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(checked_phrase_tree body call Live lower account_atom account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry (path_mapped body call _ _ M V) eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I)) Eval);destruct r;exact Flow || contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached Qz1e.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z /\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial (Witness & Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial (conj Witness Calls)).
rewrite(Qz1218.entry_body _ _ _ _ _ _ (proj1 M) Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qz35cc.

Module Qz35cd.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition recover_site(p:prog 64):=match p with
| panLang.Call _ f _ |DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")
| _=>false end.
Local Example observe_recovery:digit_observer_checked recover_site=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")outside_state_init recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_cache_band input ctxt s0 k (x t:S) site args b ls rt o hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz81.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->heap_ptr_at entry hp ->w2n hp<=w2n heap_limit ->
(forall a,w2n sponge_frontier<=w2n a ->digit_workspace_before start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\
(forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Mark:recover_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(reached_digit_workspace start x recover_site site M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) observe_recovery Mark G)as(digits & Hp & W & _).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:allocated_through(w2n a+8)(globals entry))by(exists hp;auto).
refine(recovery_cell_frame start entry a digits M(declaration_base _ _ _ D)Re Al8 Sp (Dig _ Hp) _ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1(path_mapped _ _ _ _ M Re))
(eq_refl:keeps_key workspace_key post_workspace_function recovery_body=true)Path));exact W.
- intros a High;exact(run_memory_cell recovery_body entry a Cx(initialized_recovery_writes input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,entry) Cx recovery_ws _ _ Run).
Qed.
End Qz35cd.

Module Qz35ce.
Import Qz35cc Qz35b9 Qz2b5 Qz1ba Qzd52 Qz34f2 Qz35ad Qz8f2.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)recovery_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem recovery_rollback input ctxt s0 k (x t:S) site args b ls rt o bs pl tx log msg fence first written second (owns:word 64->N->Prop) :
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz81.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
owns(n2w 88)(w2n bs+80-88) ->owns (block_key_address bs) 64 ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
runtime_tables_owning entry bs tx msg fence first owns ->authorization_tables entry written second ->
loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb (BSKey & KeyLog & LogTx & Fee & St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BSKey KeyLog KeyOwn Pre RT H Ht Sp1 (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(full_globals_sound _ _ (preserves_key_sound _ 8) _ recovery_count entry t _ (proj1 Me)Run) Fee St).
Qed.
End Qz35ce.

Module Qz35cf.
Import Qz114a Qz1e35.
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
Import Qz673 Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
(* The insertion during authorization still has a zero free head. Keep
   the directory reads without requiring a rollback traversal witness. *)
Theorem fresh_warm_directory_reads {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->instance_ready s hp row) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong (Fit & Query) M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments owns rest b len /\contained_word b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_insert_preserves_directory s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Q ltac:(congruence)
Ne Bounds Dir A Max (Strong item(or_introl eq_refl)(eq_sym Addr)) Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.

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
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz118b.
Import Qz1458 Qz1787.
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz673 Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import words alignment.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Import Qz1571 Qz1830 Qzebc.
Import Parameters.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Open Scope N_scope.



(* registered_warm_insertion threading the directory read cover X. *)
Theorem fresh_warm_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong Query M T K V Run.
destruct(runtime_warm_insertion s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final & Frame).
split;[|exact Frame].
set(extra:=fun (top:word 64) parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
(forall b len,directory_read_piece t top dir parts records zones b len ->X b len)).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep ((Packet & Heat) & Cov).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Q:owned_query 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]]. }
destruct(fresh_warm_directory_reads s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))
Q M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(directory_read_piece_origin s t hp top dir parts(external_regions parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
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
End Qz35cf.

Module Qz35d0.
Import Qz2d38.
Import Qz19d2 Qz1d1c Qzeff.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Import Qz2d15 Qz2d14 Qz1e48 Qz1eda Qz1e0e Qzefe Qz1e4c Qz1b0b Qz1659 Qzd60 Qz1395 Qz1787 Qz10e1 Qzd5b Qz10e4 Qze99 Qzed2 Qz1783 Qz17e2.
Open Scope N_scope.


Import Qz145d Qz3315 Qze96 Qz35cf Qzed2 Qz1d1d Qz1d1b Qz114a Qz1783.
Theorem fresh_warm_layout_scan {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64) ret:
mapped s ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->
index_message_separation s msg ->
runtime_tables_owning s bs tx msg fence first(fun b len=>owns b len \/Kx b len) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
gas_cell s msg 152=Word dst ->gas_cell s dst 72=Word(n2w 0) ->
w2n key+20<=dimword 64 ->
(forall x,query_words key(20)x ->exists b len,Kx b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex /\
(registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns /\index_message_separation t msg) /\
runtime_tables_owning t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\
(forall b len a,owns b len \/Kx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
gas_cell t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp & a0 & b0 & X & H & Al & Cap & Group & Bound & Pre & Cov & RC & IxCov).
assert(GroupB:instance_group s hp(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R & Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>other_segments owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:runtime_tables_owning s bs tx msg fence first K)by exact(combine_runtime_regions s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)
by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,query_words key(20)x ->exists b len,K b len /\contained_word b len x).
{ intros x W;destruct(QK x W)as(b & len & Kb & C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(read_covered_scan_swap s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).

assert(Strong:forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target).
{ intros h target P R E;apply(instance_ready_without_free_nodes s h target R);now rewrite E. }
destruct(fresh_warm_cover s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix
(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo) Slot Strong(conj Fit QKK) M T Kk V Run)as((RCt & Ixt) & FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof KK as(h1 & os & fs & wl & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & Bl & Tl & Wl & GK & ND & Bnd).
pose proof(warm_heap_unique s h1 hp Ptr H)as E1;subst h1.
assert(G:reusable_instance_group s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R & A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }

inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_ & SlotI) & Dw & _).
change(gas_cell s msg 152=Word(table_address item))in SlotI;change(table_bytes item=20)in Dw.
assert(Ai:table_address item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:has_word s(strlit "t")(table_address item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)item ->
contained_word base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(reusable_set_segment s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(apart_single_outside item bq nq Ap)Cc). }

assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments K((os++fs)++rest)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp K (os++fs) item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence) H Al Cap (Strong hp item H Ri Ai) GK Run)
as(top & arrays & Ht & At & (Sp1 & Sp2) & Origin & Rm & G2 & _).
set(mv:=replace_arrays item arrays)in *.
assert(Am:table_address mv=dst)by exact Ai.
pose proof(fresh_instance_is_reusable t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(lookup_cover_after_warm s t bs tx msg fence first owns X hp os fs (item::rest) item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv
(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0 & parts & records & zones & old & fresh & index & HPcat & _ & Block & Txw & Group2 & _ & _ & Name & _ & _ & Ready & IxAp & _).
pose proof(warm_heap_unique s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by exact(block_set_names s t ret M Run(builder_index_name false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(fresh_instance_is_reusable s hp index Ready)as(Bi & Wi & Si & Rix).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rix Bi Si(table_address index)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
assert(Apx:apart_from(fun c k=>c=table_address index /\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.

exact(proj2(Ix hp index H Name Ready(table_address index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:unchanged_index_header s t(table_address index)).
{ intros c Cc;exact(Keep(table_address index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(builder_cover_after_warm s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:instance_group t top(below_owns prefix_base written)[auth_row written a0;auth_row second b0]).
{ apply(group_data_frame s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(fresh_instance_is_reusable s hp r(proj1(proj1 GroupB r Ir)))as(Br & Wr & Sr & Rr).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88 & L24 & Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->apart_from(instance_segments row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(pair_group_after_warm_ex s t t hp top X[auth_row written a0;auth_row second b0]mv prefix_base written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:runtime_tables_owning t bs tx msg fence first owns)by exact(runtime_table_restriction t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(read_covered_scan_swap t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/instance_segments mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(read_covered_scan_mono t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+ destruct(Bound base len Xb)as(B1 & B2 & B3);split;[exact B1|split;[exact B2|lia]].
+ destruct Rmv as(Bm2 & Wm2 & Sm2 & Rpm);exact(reusable_table_contents_segments t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(runtime_table_restriction t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+ exact(reusable_set_high s t hp item key value ret Ri H Cap M Ti Kk V Run).
+ rewrite<-Ai;exact(table_contents_free_head t top _ _ _ _ (proj2(proj2(proj2 Rm)))).
Qed.
End Qz35d0.

Module Qz35d1.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz35d0.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark (s t:S) key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query 20 Kx key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).

assert(Slot:gas_cell s msg 152=Word tab).
{ unfold gas_cell;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:gas_cell s tab 72=Word(n2w 0)).
{ unfold gas_cell;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
gas_cell t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key 20 x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct(fresh_warm_layout_scan s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns None (Build_record_table 152 20 24 4) tab key value ret (proj1 Sc) ltac:(now left) I Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ exact(eq_trans Warm(eq_sym Free)).
+ apply Mw;lia.
+ apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None (Build_record_table 152 20 24 4) tab key value ret M Fr Sub ltac:(now left) I Slot T K V Run _ Data).
intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qz35d1.

Module Qz35d2.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark (s t:S) (block:bool) row dst key value ret Kx:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row(mark_schedule(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
gas_cell s (mark_holder(Some block) bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning s bs tx msg fence first Kx ->owned_query (record_key_size row) Kx key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s /\tx_rows_ready s tx ->live t /\tx_rows_ready t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys (Fit & Cover) T K V Run (((L & (Sc & Ix) & Tb & Wt) & Data) & Rows0).
assert(Step:forall R:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first R ->
Lay t /\Scan t owns /\runtime_tables_owning t bs tx msg fence first R /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,w2n heap_limit<=w2n a ->memory t a=memory s a) /\
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(join_reservations s bs tx msg fence first owns _ (proj1 Sc)
(join_reservations s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,query_words key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\contained_word b len x).
{ intros x Hx;destruct(Cover x Hx)as(b & len & O & C);exists b,len;auto. }
destruct block.
- destruct(block_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(tx_leaf_layout_scan_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt & St & New & Keep & High & Warm & _).
split;[exact Lt|split;[exact St|split;[exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror(or_intror O)) New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_ & _ & _ & Keep & _).
refine(loop_mark_rows s t bs tx msg fence first owns (Some block) row dst key value ret (proj1 Sc) Member Off Slot M T K V Run Rows0 _).
intros j J;unfold gas_cell;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & End & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt & St & _ & Keep & High & Warm).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+ destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+ apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+ apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Mw;lia.
+ inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ apply Mw;lia.
+ apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some block) row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+ destruct block;[exact I|];split;[|intros ->;change(List.In 16 [8;24;40;56])in Off];simpl in Off;lia.
+ intros R _ ((RT & _) & _);destruct(Step R RT)as(_ & ((_ & Cat) & Sep) & New & _);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qz35d2.

Module Qz35d3.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz35d1.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.

Import Qz1e12 Qz874 Qz873 Qz1d2f Qz17c Qz35d2.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->live call /\tx_rows_ready call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->live z /\tx_rows_ready z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true account_index_table dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left) I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 8 20 24 32) dst key (n2w 1) v Kx Mx Rec Sub Pl Bo Link ltac:(now left) ltac:(now left) Slot R Q Dst Key Val Eval Seed).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false (Build_record_table 40 52 56 8) dst key (n2w 1) v owns Mx Rec Sub Pl Bo Link
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key (n2w 1) v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End Qz35d3.

Module Qz35d4.
Import Qz35d3 Qz35b5 Qz34f2 Qz35ad Qz182f Qz35b0 Qz3312.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz35d1.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.

Import Qz1e12 Qz874 Qz873 Qz1d2f Qz17c Qz35d2.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).

Theorem journal_loop_mark_site (x z:S) field body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
gas_cell head tab 72=Word(n2w 0) ->gas_cell head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->(live call /\tx_rows_ready call tx) ->fee_links tx log call ->untouched_storage call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning call bs tx msg fence first Kx /\owned_query 20 Kx key
end) ->(live z /\tx_rows_ready z tx) /\fee_links tx log z /\untouched_storage z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct(account_setter_entry x field body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & Fields & Actual).
assert(Apply:forall side row Kx,
List.In row(mark_schedule side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
gas_cell call (mark_holder side bs tx msg)(record_offset row)=Word dst ->
runtime_tables_owning call bs tx msg fence first Kx ->
(match side with Some block => (block=true ->row=account_index_table) /\owned_query (record_key_size row) Kx actual|None=>True end) ->
has_word call(strlit "t")dst ->has_word call(strlit "key")actual ->has_word call(strlit "value")(n2w 1) ->
fee_links tx log z /\untouched_storage z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual (n2w 1) v
(join_reservations call bs tx msg fence first owns Kx RT Extra) Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only & Size & Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b & len & O & C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg & Dom & Slot & Dst & Key & Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some true) account_index_table Kx ltac:(apply in_or_app;right;now left) I Slot R
(conj(fun _=>eq_refl)Q) Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
exact(Apply (Some false) (Build_record_table 8 20 24 32) Kx ltac:(now left) ltac:(now left) Slot R
ltac:(split;[discriminate|exact Q]) Dst Key Val).
- set(key:=block_key_address bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(Apply (Some false) (Build_record_table 40 52 56 8) owns
ltac:(unfold mark_schedule,tx_rows;cbn[List.In];tauto) ltac:(right;right;left;reflexivity) Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
destruct Hint as(key & Kx & Name & R & Q).
change(has_word x(strlit "addr")actual)in Actual;unfold has_word in Actual,Name;rewrite Name in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call ev 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;left;reflexivity);exact TabChild. }
change(gas_cell call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
refine(Apply None (Build_record_table 152 20 24 4) Kx ltac:(now left) I _ R I Dst Key Val).
change(gas_cell call msg 152=Word tab);unfold gas_cell.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed))))) by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Qz35d4.

Module Qz35d5.
Import Qz1e8d.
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
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz159 Qz1e84 Qz6e3 Qz679 Qz8f Qz4a Qz4f Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz81 Qz51.
Import lemmas.
Import Qz1e89.
Import extra.
Import Qz7 Qz416 Qz414 Qz698 Qz41a Qz697 Qz418 Qz378 Qz16e6 Qzc08 Qzc06 Qze99 Qzebc Qzeed Qz6f5.
Import Qz89.
Import Qz1e85 Qz54 Qz107e.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Theorem receipt_hash_count {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "journal_n"] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz54.state_frame t=Qz54.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Import Qz1e89.
Import extra.
Import Qz109d Qz16d.

Import Qz1e88 Qz12a8 Qzddd Qz1e82 Qz54 Qz2dd.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem receipt_account_count {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(ProofBatch0088.Qz1e82.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz35d5.

Module Qz35d6.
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
Import Qz1c6 Qzd4 Qz3 Qz1 Qz1675 Qz4a Qzd52 Qz34fd Qzdcd Qz1554 Qz1ba Qzdd2 Qz184 Qz18 Qz81 Qz54 Qz3212 Qz34fe Qzdd3 Qz5 Qz890 Qz159 Qz8f Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem mutable_jset_writer {F}(s t:state 64 F)hp tx log tab key val ret field:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
aligned 3 hp ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->List.In field [16;48;64] ->leaf_table_slot s tx field tab ->owner_journal s tx log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log /\ owner_journal en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot (Hist & num & Count & CapN & Targets) Run.
set(root:=function_body guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(jset_records_all_key_frames root start s t hp log n tab ret M H Fit ltac:(lia) J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(publication_unique s z other (proj1 M) Site Reach)as <-.
unfold heap_ptr_at in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(jset_publishes_catalog root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tb)
M H Fit ltac:(lia) J Cap Count T (ex_intro _ field(conj Field Slot)) Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(publication_unique s z zz (proj1 M) Site Reach2)as <-.
pose proof Count as N.
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(owner_hist_at_entry s z en tx log hp next n Hist Count H Older D B
ltac:(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size) Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite frame_slot_offset by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(gas_cell z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell;rewrite Older;[exact Sl| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz35d6.

Module Qz35d7.
Import Qze97 Qzf0d Qz34f5 Qz2481 Qz1839.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz662 Qz6aa Qz8b7 Qz118b Qzd4 Qz3 Qz1 Qz1674 Qz4a Qzd5e Qz1695 Qzd52 Qzdcb Qz1ba Qz1842 Qz18 Qzc0c Qz15c7 Qz2786 Qzd5d ProtectedGlobal Qzed2 Qz3212 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz1694 Qz10e4 Qz22e7 Qzd6f.
Import Qzef0 Qzc06 Qz153e Qz154a Qzeed.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma runtime_set_history (s t:state 64 F) (in_block:bool) row tab key value ret:
runtime_tables_owning s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log journal_bytes ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:reusable_instance_group s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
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
destruct(linked_ordered_insertion s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros (Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key (routine_keeps_global journal_key 16) (function_body guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Check s t _ (proj1 M) Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off FitO;unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt FitO.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(W _ _ _ Log);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold heap_ptr_at in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
gas_cell t(journal_slot log i)o=gas_cell s(journal_slot log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(table_address item=table_address r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(replace_arrays item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->] Seg;apply(proj2(proj1 Kept (replace_arrays item a) ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(retained_keys_transport s t log(w2n num)(w2n num)hp stop item(replace_arrays item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(journal_key_region_grow hp item ky stop Region (proj1 Span)).
-- exact(key_region_after_insertion t hp item ky stop a Fresh Region New (proj1 Span)).
+ assert(Ne:table_address item<>table_address r)by(intro E;assert(Bb:bool_decide(table_address item=table_address r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(retained_keys_transport s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame (fun k R=>journal_key_region_grow hp r k stop R (proj1 Span)) Saved))].
apply(widen_truncate_row t hp stop r (proj1 Span));apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(row_binding_member s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by (clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End Qz35d7.

Module Qz35d8.
Import Qz35d7 Qz673 Qz8c5.
Import Qze99.
Import Qz3.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.

Import Qz16ea Qz1837 Qzc0c Qz184 Qzd60 Qz35ad Qz35ae Qz1e5d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3312 Qz35b3 Qzf79 Qz1f17 Qz18 Qze1 Qze3 Qz1 Qz378 Qz6a4.

Import Qz2482 Qz35b4 Qz2480 Qz662 Qzefe Qz1829 Qz1321 Qz3055 Qz1342 Qzc06 Qz1787 Qz6aa.

Theorem mutable_set_rollback (s t:S)bs tx msg fence first owns log row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns log journal_bytes ->
List.In row tx_rows ->record_offset row<>32 ->
gas_cell s tx(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_query (record_key_size row) owns key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run (Links & J) St.
split.
- split.
+ exact(payment_runtime_set_by s t bs tx msg fence first owns false row dst key value ret
Group Bs Tx Links ltac:(discriminate) Member Slot M T K V (or_intror Q) Run).
+ exact(runtime_set_history bs tx log msg fence first owns s t false row dst key value ret
Group Bs Tx Log Links ltac:(discriminate) Member Slot M T K V (proj1 Q) (proj2 Q) Run J).
- refine(mark_keeps_untouched s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Diff Slot M T K V Run St _).
pose proof(proj1(mark_keeps_regions s t bs tx msg fence first owns (Some false) row dst key value ret
Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold gas_cell;apply(Keep tx 72 _ Tx).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz35d8.

Module Qz35d9.
Import Qz1c2f.
Import Qz35d6 Qz35d8 Qz34f2 Qz35ad Qz35ae Qz34f6 Qzd60 Qz184 Qz1e5d Qzf0d Qz3212.
Import HostMemory.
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
Import Qzd65 Qz22e9 Qz1843 Qz107e Qz8b7 Qzd4 Qz3 Qz1 Qz1e6f Qzd62 Qz4a Qzd52 Qz18 Qz2ac Qz673 Qz81 Qz54 Qzed2 Qz2347 Qz2482 Qz15bf Qz1e65 Qz15c3 Qz1845 Qzdd3 Qz670 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Import alignment.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Theorem mutable_jset_rollback (s t:state 64 HostMemory.HostMemory)bs tx log msg fence first (owns:word 64->N->Prop) spec dst key val rv:
mapped s ->owns bs 80 ->owns tx 72 ->owns log journal_bytes ->creation_journal_names s log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
List.In(record_offset spec)[16;48;64] ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->runtime_tables_owning s bs tx msg fence first owns ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
fee_links tx log s ->untouched_storage s tx fence ->
fee_links tx log t /\untouched_storage t tx fence.
Proof.
intros Ms OwnB OwnT Jown (J & Cap) Before After Member Off Slot Mut Query Tab K0 Value R Run (Links & J0) St.
pose proof R as(h & os & fs & ws0 & Ptr & Ah & Max & BL & TL & MF & Ff & Fh & Bs & Ts & _ & Tr & _ & _ & _ & Bounds).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & _ & (Dd & _) & _).
destruct(mutable_jset_writer s t h tx log dst key val rv (record_offset spec) Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)
J Cap Tab K0 Value Ah ltac:(lia) ltac:(lia) Mut (conj Dd Slot) J0 Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write & Je).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(reserved_tables_across_journal s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown
(Nm _ (or_introl eq_refl)) (Nm _ (or_intror(or_introl eq_refl))) Dom Byte Write)as Ren.
assert(L:caller_table_links en).
{ refine(payment_links_window s en bs tx msg fence first h top owns log journal_bytes 0 R Ptr Top
(proj1 Span) (or_intror(conj Before After)) (or_introl Jown) _ _ Dom Byte (N.le_0_l _) (or_introl eq_refl) _ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Se:untouched_storage en tx fence).
{ refine(untouched_by_frame s en tx fence St _ Dom _).
- destruct St as((addr & _ & (_ & Field0) & _ & Low & High) & _).
intros tab Sl;rewrite Field0 in Sl;injection Sl as <-.
split;[rewrite <-Field0|split];unfold gas_cell;apply Write;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia) Field (path_mapped _ _ _ _ Ms Visit) T K V Query Exec (conj L Je) Se)
as((Lf & Jf) & Sf).
split;[exact(conj(caller_table_links_frame fin t End Lf)(admission_journal_frame fin t tx log End Jf))|].
change(untouched_storage (state_frame t) tx fence);rewrite End.
exact Sf.
Qed.
End Qz35d9.

Module Qz35da.
Import Qz107e.
Import Qz35c8 Qz2d37 Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Theorem reserved_sponge_frame (start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->heap_ptr_at entry hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n heap_limit<=w2n a ->memory t a=memory entry a) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry ->live t /\(tx_rows_ready entry tx ->tx_rows_ready t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
pose proof Tb as(hq & a0 & b0 & Hq & Al & Cap & Grp).
pose proof(warm_heap_unique entry hq hp Hq H)as ->.
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia) Dm Bm (fun a Bound Hi=>Band a ltac:(lia) Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qz35da.

Module Qz35db.
Import Qz35cc Qz35b9 Qz35af Qz35d5 Qz8f2 Qzdef Qz35c1 Qz1ba Qz35d9 Qz8c5.
Import Qz1.
Import Qz107e.
Import Qz35c8 Qz2d37 Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.


Import Qz35da Qz1e8d Qz1e85 Qz25b8 Qz673 Qz662 Qz889 Qz17c Qz318 Qz19d2 Qz1e8e Qz1e Qz54.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")outside_state_init root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in
live owns s ->exists en fin,reached root s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")clen /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
live larger en /\owned_query 32 larger hp /\(tx_rows_ready s tx ->tx_rows_ready en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_ & (Sc & _) & (hq & a0 & b0 & Hq & Al & Cap & _) & _) & _).
pose proof(warm_heap_unique _ hq hp Hq H)as ->.
destruct(receipt_hash_count s t hp clen _ _ _ ret Ms H Cap Clen (reached_set_code_workspace start s M Base Root) Run)
as(en & fin & Visit & Hh & Hc & Loc & Top & Span & AllNames & Dm & Bm & Keep & Eu & Back).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In] in I|-*;tauto).
pose proof(aligned_heap_next hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm (fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n sponge_frontier)with 2701132496;change(w2n heap_limit)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid & Rows).
assert(Group:runtime_tables_owning en bs tx msg fence first larger).
{ refine(runtime_tables_with_block s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate (proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns (block_key_address bs) (w2n pl)
ltac:(lia) A B KeyOwn Pre (proj1 Sc) H Top ltac:(lia) (Names _ (or_introl eq_refl))
(Names _ (or_intror(or_introl eq_refl))) Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);change(dimword 64)with 18446744073709551616 in *;lia).
split;[exact Fit|].
intros x(j & Jj & ->);exists hp,32;split;[right;auto|unfold contained_word].
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Qz35db.

Module Qz35dc.
Import Qz35d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qz4a Qzde Qzf51 Qz1e82 Qz1e85 Qzc14 Qz2dd Qz64 Qz1 Qz8f Qz6e3 Qz64f.
Import asm.
Import Qz1e86.
Import extra.
Import Qz1e87 Qz1e89 Qz1e8a Qzddd Qz54 Qzd4 Qz2dd Qz1 Qz2ac Qz4f Qz159 Qz4a Qz1e88.
Import Parameters.
Import Qz1e8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz889 Qz17c Qz318.
(* Both allocation paths preserve the world-state pointer. *)
Local Example updates_ws:keeps_key(strlit "ws")outside_state_init code_account_updates=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem receipt_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice_high s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back & Hi).
assert(HS:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(mapped_preserved _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(apply G;discriminate) ltac:(intros k [<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia)) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(receipt_account_count c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back & Hi).
eapply(Same fin);[exact(mapped_preserved _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame (proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1(path_mapped _ _ _ _ M Body)) updates_ws Visit)) Keys Hi Pc) Exec).
Qed.
End UpdatesHigh.
End Qz35dc.

Module Qz35dd.
Import Qz35cc Qz35b9 Qz35af Qz35d5 Qz8f2 Qzdef Qz35c1 Qz1ba Qz35d9 Qz8c5.
Import Qz1.
Import Qz107e.
Import Qz35c8 Qz2d37 Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.


Import Qz35da Qz1e8d Qz1e85 Qz25b8 Qz673 Qz662 Qz889 Qz17c Qz318 Qz19d2 Qz1e8e Qz1e Qz54.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz35db Qz35dc Qz1659 Qzddd.
Theorem reserved_set_code (start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start root s ->
heap_ptr_at s hp ->has_word s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->owns(block_key_address bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp /\len=32)in

has_word s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x /\tx_rows_ready x tx in
(forall en x y v dst desc,reached root s set_code_updates en ->reached set_code_updates en(function_body guestFn_jset)x ->
owned_query 32 larger hp ->has_word x(strlit "t")dst ->has_word x(strlit "key")hp ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word dst ->Q x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Old)
as(en & fin & Visit & Hh & Hc & Loc & Eu & Back & Jen & Words & Rows & TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y /\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->state_frame y=state_frame x ->Q x ->Q y).
{ intros x y My E ((Jx & Rx) & TrackX).
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y (proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
split;[|change(tx_rows_ready(state_frame y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own) Ord Fr x y Mx (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gts & _);exact Gts. }
assert(CodeEn:has_word en(strlit "code")ptr).
{ unfold has_word in *;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key K;unfold has_word in *;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y /\(Track x ->Track y)) ->Q y)
by(intros x y (_ & Tx) (Ly & Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(receipt_code_updates en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx (proj1 Qx) E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx) E))fin ret Ts Hh CodeEn Hc Eu (conj (conj Jen(Rows Rd))TrackEn)).
- intros x((((_ & _ & (h0 & a0 & b0 & H0 & Al0 & Cap0 & _) & _) & _) & _) & _);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx & Rx) & J0).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a) High Fr (or_introl Pre) BsA ArrF BsW ltac:(lia) Sp Pl Bo Bt Mt Tw Jx)as(Jy & Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound) L
(Nm _ (or_intror(or_intror(or_introl eq_refl)))) Fee St). }
destruct(Same fin t(mapped_preserved _ _ _ _ Run Ms)Back End)as((Lt & Rt) & Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(runtime_table_restriction t bs tx msg fence first larger owns (fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Qz35dd.

Module Qz35de.
Import Qz2d34 Qz2d5f Qz1e65 Qz35cd Qz2e2f Qz1e63.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz3310 Qz330c Qz330e Qz16af Qz170b Qzde.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).


Theorem loop_journal_data (s t:S) hp top cnt:
mapped s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->
frame_record ev ->owns log journal_bytes ->creation_journal_bounds bs tx log bo arr floor ->
P s ->Scan t ->P t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned (BL & LB & BA & AT & AF)
((Sc & _) & Cache & (Storage & cap & Hcap & Account) & Link & (src & From & Src) & dst & To & Dst) St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Fp & _).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:heap_ptr_at t top)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:journal_older_frame s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(tx_rows_ready_hole_below s t bs tx msg fence first owns log journal_bytes hp top Tables Owned ltac:(lia) ltac:(lia) R Ptr After (proj1 Span) Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(journal_keeps_creation_rows s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _) Storage Account Ts Dom Byte Old)as(Empty & Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(raise_account_row t tx hp top Ready(proj1 Span)))))|].
split.
- unfold gas_cell;rewrite Write;[exact Link| |];destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell s msg j).
{ intros j Hj;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w & item & Gaps & Place & Live0 & Journal & Group) &
(u & q & other & bytes & Region & MsgGap & Own & End & Work & Placed & L & Gap & Apart & Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=cache_ownership w item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:runtime_tables_owning s bs tx msg fence first R).
{ exact(join_reservations s bs tx msg fence first owns _ Tables
(join_reservations s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h & H & A & Max & Base & Ready).
pose proof Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Fit & _).
pose proof Ready as(_ & (_ & Slot) & _ & Size & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a /\exists b len,R b len /\contained_word b len a /\
~(w2n log<=w2n a<w2n log+journal_bytes)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:runtime_tables_owning t bs tx msg fence first R).
{ refine(reserved_tables_across_journal s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned) _ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a (_ & b & len & O & (Low & High) & Away);apply Old;[|exact Away].
destruct Full as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:cache_placed t w bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t w bs lo hi (table_address item) Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists (n2w 88),(w2n bs+80-88).
split;[right;left;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:live_cache t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(cache_regions_frame s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low & _);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(instance_segment_after_header s hp item (proj2(proj2(proj2(proj2 Ready)))) b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold contained_word in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+ exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(runtime_table_restriction t bs tx msg fence first R X (fun _ _ O=>or_intror(or_introl O)) New))))).
+ exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(runtime_table_restriction t bs tx msg fence first R other (fun _ _ O=>or_intror(or_intror O)) New)))))))).
Qed.
End Transfer.
End Qz35de.

Module Qz35df.
Import Qz2d34 Qz2d67.
Import Qz1d1d.
Import Qz2d66 Qz17c9.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).

Definition commit_layout (s:S):=Lay s /\Scan s owns /\authorization_tables s written second /\
forall a,(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a ->
memory s a=memory head a.

Theorem loop_account_layout (s t:S) row dst key value ret:
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
List.In row tx_rows ->~List.In(record_offset row)[8;24;40;56] ->record_offset row<=64 ->
strong_transaction_target s row dst ->gas_cell s tx(record_offset row)=Word dst ->
owned_query (record_key_size row) owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
commit_layout s ->commit_layout t /\
((record_offset row=16 \/record_offset row=48) ->tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M Fr Sub Pl Bo Link Member Off Size Linked Slot (Fit & Cover) T K V Run (L & (Sc & Ix) & Tb & Wt).
pose proof(join_reservations s bs tx msg fence first owns owns (proj1 Sc) (proj1 Sc))as Full.
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns owns row dst key value ret M L Ix Full Sub Member Off Size Linked Slot Fit Cover T K V Run)as(Lt & St & New & Stable & High & Warm0 & _ & Exp).
split.
2:{ intros Offs Rows.
refine(tx_rows_after_strong_set s t bs tx msg fence first owns row dst key value ret (proj1 Sc) Member Offs Slot M T K V Run Rows _ Exp).
intros i OffI;unfold gas_cell;apply(Stable tx 72 _(or_introl ltac:(apply Sub;left;left;right;auto))).
destruct(proj1 Sc)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & Fm & Mf & Fp & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Keep:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O;exact(Stable b len a(or_introl O))).
assert(Warm:forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s msg 152=Word(table_address r) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a)
by(intros h r H Rr;exact(Warm0 h r 152 H Rr(or_introl eq_refl))).
split;[exact Lt|split;[exact St|split;[exact(tables_of_layout_ex t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _ & _ & _ & _ & Bind & Gr & _).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep (n2w 88)(w2n bs+80-88));[apply Sub;left;apply message_prefix_region|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
- destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(lia) ltac:(lia) Early)as(b & len & O & C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
- apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
- apply High;destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mw;lia.
- inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_ & Sl) & _);change(gas_cell s msg 152=Word(table_address r))in Sl.
assert(E:tab=table_address r).
{ unfold gas_cell in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:instance_segments r(table_address r)88)by(left;auto).
pose proof(ready_segments_below s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply Mw;lia.
- apply Mw;lia.
Qed.
End Storage.
End Qz35df.

Module Qz35e0.
Import Qz1321.
Import Qz35df Qz2d6a Qz2d69 Qz2d3e Qz1783 Qz2d24 Qzdcd.
Import Qz1d1d.
Import Qz1843.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Theorem loop_journal_layout (s t:S) (next cnt:word 64):
mapped s ->frame_record ev ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->
owns log journal_bytes ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->aligned 3 next=true ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n next /\w2n next<=w2n heap_limit /\journal_write_frame s t hp next log) ->
L s ->L t.
Proof.
intros Ms Fr Pre Ord OwnLog JLo JB BA AT ArrF PB MT TW G Dm Bm Al Grow (Lay & (Sc & Ix) & Tb & Wt).
assert(JHi:w2n log+journal_bytes<=w2n tx)by lia.
pose proof Tb as(hp & a0 & b0 & H & Alh & Cap & Grp).
destruct(Grow hp H)as(Lo1 & Hi1 & Write).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique_rd _ h1 hp H1 H)as E1;subst h1.
assert(Ht:heap_ptr_at t next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt hp)as HL;change(dimword 64)with 18446744073709551616 in HL.
assert(Band:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a).
{ intros a Hi Hole;apply Write;[left;exact Hi|lia]. }
assert(Span:w2n hp<=w2n next<=w2n heap_limit)by lia.
destruct(authorization_layout_hole_frame_sz_rd s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp next log journal_bytes
Lay Ix Ms H Ht Al Span
(fun old fresh warm _ _ _ G0 a C=>lookup_cells_avoid_hole_sz_rd s bs tx msg fence first hp log journal_bytes owns old fresh warm RT OwnLog JLo JHi H G0 a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm Band)as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).

split;[exact Lt|split;[exact(conj(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns _ RCt)Ixt)|split]].
- assert(Ab:forall a:word 64,w2n written<=w2n a ->w2n log+journal_bytes<=w2n a)by(intros ax Wax;lia).
exact(authorization_tables_frame s t written second hp next Tb H Ht Al Span Dm Bm(fun a Wa Ha=>Band a Ha(or_intror(Ab a Wa)))Ord).
- intros a Hit;rewrite<-(Wt a Hit).
pose proof(authorization_tables_floor s written second hp Tb H).
destruct(auth_band_cases start bs pl bo ev msg tab a Hit)as[W|(EndA & _)];[|apply Band;lia].
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct Inside;apply Band;lia.
+ subst a;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n next<=scratchStart)in Hi1.
apply Write;[right|];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;apply Band;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Storage.
End Qz35e0.

Module Qz35e1.
Import Qz35de Qz3313 Qz2d34 Qz2d67 Qz1659.
Import Qz170e Qz1d1b.
Import Qz35e0 Qz1e6f Qz1e73.
Import Qz1321.
Import Qz35df Qz2d6a Qz2d69 Qz2d3e Qz1783 Qz2d24 Qzdcd.
Import Qz1d1d.
Import Qz2d66 Qz17c9.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x /\tx_rows_ready x tx).
Lemma code_48_set (s t:S) dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->frame_record ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->gas_cell head msg 152=Word tab ->
owned_query 32 owns key ->gas_cell s tx 48=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run ((Ls & Data) & Rs).
pose proof Ls as(LayS & (Sc & Ix) & _).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(strong_target_of_rows s tx row48 dst Rs (or_intror eq_refl) Slot)as Strong.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia) Strong Slot Q T K V Run Ls)as(Lt & NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->runtime_tables_owning s bs tx msg fence first R ->
runtime_tables_owning t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(join_reservations s bs tx msg fence first owns R (proj1 Sc) RT)as Full.
assert(QR:owned_query 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & O & Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(tx_leaf_layout_scan_strong_s s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia) Strong Slot (proj1 Q) (proj2 QR) T K V Run)as(_ & _ & New & _).
exact(runtime_table_restriction t bs tx msg fence first _ R (fun b len O=>or_intror O) New). }
split;[split;[exact Lt|]|exact(NextRows (or_intror eq_refl) Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t (Some false) row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc ((RT & _) & _);destruct Lt as(_ & ((_ & Cat) & Sep) & _).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish (root:prog 64)(entry s t:S) dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
owned_query 32 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
gas_cell s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link (J & Cap) Q Tab K0 Value Slot Run ((Init & Data) & Rows).
pose proof Geo as(Before & JB & BA & AT & FloorLo).
pose proof Init as(_ & (R & _) & _).
pose proof(proj1 R)as(h & os & fs & ws0 & H & _ & Max & BL & TL & MF & Ff & Fh & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:gas_cell en tx 48=Word dst).
{ unfold gas_cell;rewrite Write;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) ltac:(lia) Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data (proj1(proj2 Mid)))as(MidData & Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia) Link Q Field T K V Exec (conj(conj Mid MidData)(Rnext Rows)))as(Last & Rd).
split;[|change(tx_rows_ready(state_frame t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto) Ord Fr fin t(mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End Qz35e1.

Module Qz35e2.
Import Qz6a5.
Import Qz35cc Qz35b9 Qz35af Qz35d5 Qz8f2 Qzdef Qz35c1 Qz1ba Qz35d9 Qz8c5.
Import Qz1d8e Qz1010 Qz473 Qzd62 Qz140e.
Import Qz35dd Qz35e1 Qz1bd2 Qzab0 Qz2d2b Qz2d25 Qz1715 Qz123e Qz8b8 Qz1e6f Qzd65 Qz8b7 Qz1659 Qz81.
Import Qz1.
Import Qz107e.
Import Qz35c8 Qz2d37 Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.


Import Qz35da Qz1e8d Qz1e85 Qz25b8 Qz673 Qz662 Qz889 Qz17c Qz318 Qz19d2 Qz1e8e Qz1e Qz54.
Import lemmas.
Local Abbreviation root:=(function_body guestFn_set_code).
Import Qz35db Qz35dc Qz1659 Qzddd.

Theorem authorization_code_site (start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body call ->
reached deleg_body call valid_authority_body hs ->has_word hs(strlit "authority")key ->owned_query 20 owns key ->
lreach valid_authority_body hs q u ->calls_here q(strlit "set_code")xs ->Qz81.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->finish_or_error o ->lower<=clock t ->
frame_record child ->(forall a len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet endp a len ->owns a len) ->
creation_journal_bounds bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->gas_cell head msg 152=Word tab ->
(forall x,reached deleg_body call(function_body guestFn_jset)x ->creation_journal_names x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
(forall (R:word 64->N->Prop) p x y v,(forall a len,owns a len ->R a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->tx_rows_ready x tx ->(live R y /\tx_rows_ready y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->tx_rows_ready s tx ->(live owns t /\tx_rows_ready t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(lreach_reached _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(delegation_set_code_entry call u q xs b ls rt (proj1 Mc) Ru Here Enter)as(-> & ptr & clen & Hcode & Hlen & _).
pose proof(valid_body_mutation_addr hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(quiet_call_finishes_as_return u t (strlit "set_code") xs _ ls rt o (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[ret ->].
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_ & _ & (hp & a0 & b0 & H & _) & _) & _).
pose proof Geo as(BL & LB & BA & AT & AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base (reached_trans _ _ _ _ _ _ Root At) H Hlen Run Fr ltac:(apply Sub;left;apply message_prefix_region) ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia) AF BsW Ord Sp Pl ltac:(lia) ltac:(lia) Mt Tw Hcode ltac:(apply Sub;left;right;auto) _ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first (fun a len=>owns a len \/(a=hp /\len=32))
row dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))
_ _ _ (Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V (proj1(proj1(proj1(proj2(proj1 OldX))))) EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
set_code_updates en x y dst hp desc v (path_mapped _ _ _ _ (Mu:mapped s) Visit) Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj))) Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh (X & RX) EvalX.
pose proof(reached_return_time _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step (fun a len=>owns a len \/(a=hp /\len=32)) p x y v (fun _ _ O=>or_introl O) Kind
(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr) _ EvalX ltac:(lia) X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a & len & O & Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Qz35e2.

Module Qz35e3.
Import Qz2d34 Qz2d5f.
Import Qz170e Qz1d1b.
Import Qz35e0 Qz1e6f Qz1e73.
Import Qz1321.
Import Qz35df Qz2d6a Qz2d69 Qz2d3e Qz1783 Qz2d24 Qzdcd.
Import Qz1d1d.
Import Qz1843.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).
Lemma commit_layout_same s t:owns fence(w2n first-w2n fence) ->w2n written<=w2n second ->
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros owned Ord M E D B A.
- destruct A as(Layout & Gr & Pair & Words).
pose proof Pair as(h & a & b & Ptr & Al & Max & _).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+ refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s t h h Ex Layout (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+ exact(authorization_tables_frame s t written second h h Pair Ptr Top Al ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
+ intros;rewrite Mem;auto.

Qed.

Theorem loop_jset_layout (entry s t:S) key rv:
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
creation_journal_names s log ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
L s ->L t /\(tx_rows_ready s tx ->tx_rows_ready t tx).
Proof.
intros M At Addr Q Base Fr (Before & JB & BA & AT & FloorLo) PB MT TW Ord Link (J & Cap) (Storage & hp & H & Account) Run Init.
pose proof Init as(_ & (R & _) & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(dst & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer_frame commit entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte (fun a Hi=>Write a(or_introl Hi)))as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word dst)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec dst).
{ apply(creation_account_destination en tx h dst Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.

assert(Grow:forall q,heap_ptr_at s q ->w2n q<=w2n top /\w2n top<=w2n heap_limit /\journal_write_frame s en q top log).
{ intros q Hq;rewrite(warm_heap_unique_rd _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(loop_journal_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply message_prefix_region) Ord Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
pose proof(loop_account_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en fin modified_account_spec dst key val v Me Fr Base PB ltac:(lia) Link Member ltac:(vm_compute;intuition discriminate) ltac:(unfold modified_account_spec;cbn;lia) Strong Field Q T K V Exec Mid)as(Last & NextRows).
split.
2:{ intros Rs;change(tx_rows_ready(state_frame t)tx);rewrite End.
apply(NextRows (or_introl eq_refl)).
refine(tx_rows_ready_hole_below s en bs tx msg fence first owns log journal_bytes h top (proj1 R) Jown After ltac:(lia) Rs H Top (proj1 Span) Dom Byte _).
intros a Hi Hole;apply Write;lia. }
exact(commit_layout_same fin t ltac:(apply Base;left;right;auto) Ord (mapped_preserved _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End) Last).
Qed.
End Storage.
End Qz35e3.

Module Qz35e4.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz3310 Qz330c Qz330e Qz16af Qz170b Qzde.
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables (ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns /\index_message_separation u msg).

Theorem loop_commit_data input ctxt s0 k lower (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start commit s ->lower<=clock t ->
creation_journal_names s log ->
mapped s ->has_word s(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc & Ix) & Cache & Rows & Link & (src & From & Src) & dst & To & Dst) End.
assert(Reg:registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time (or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next & _ & CT).
pose proof(proj1 Sc)as(h & os & fs & wm & Ptr & A & Max & Bt & Tf & Fm & Mf & First & _).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL & LB & BA & AT & AF).
destruct Names as(J & Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a).
{ intros a [->|Cases].
- left;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold contained_word;destruct Cases as[->| ->];rewrite frame_slot_offset by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo & Hi & _);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(registered_regular_commit_cells s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia) ltac:(lia) ltac:(lia) J Cap Reg Rows Run)as(_ & _ & Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold gas_cell;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold gas_cell;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.
End Qz35e4.

Module Qz35e5.
Import Qz35cc Qz35d9 Qz35c1 Qz1e67 Qz1e66 Qz8c5.
Import Qz2d34.
Import Qz35e3 Qz35e4 Qz1e6b Qz1d1b Qz170e Qz1e5e Qz1e68 Qz1e69 Qzd6a.
Import Qz35e0 Qz1e6f Qz1e73.
Import Qz1321.
Import Qz35df Qz2d6a Qz2d69 Qz2d3e Qz1783 Qz2d24 Qzdcd.
Import Qz1d1d.
Import Qz1843.
Import Qz2d4a Qz2d4b Qz2d4c.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz3312 Qz1e63 Qz8c5 Qz6aa.
Import Qz2d16 Qz2d18 Qz35ca Qz1e30 Qz1e2f Qz1d2a Qz1e20 Qzde Qz4a Qz1828 Qz662 Qz673 Qz3313 Qz140e Qz182f Qz16af Qz170b.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R /\index_message_separation s msg).

Variables (head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex).
Local Abbreviation Lay:=(fun u=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(function_body guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower (en t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start commit en ->lower<=clock t ->
creation_journal_names en log ->
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->frame_record ev ->
creation_journal_bounds bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->gas_cell head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t /\(tx_rows_ready en tx ->tx_rows_ready t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run (Layout & Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence /\L x /\(tx_rows_ready en tx ->tx_rows_ready x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St & hp & H & A) & Ls & Ready & TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0 & B0 & L0 & Fee & St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z (proj1(proj1(proj1(proj2 Ls)))) Owned Eq Dom Byte Fee St0). }
2:{ exact(commit_layout_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq & Hq & Rq).
exists hq;split;[unfold heap_ptr_at;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0 & Sl & Ry).
exists r0;split;[unfold gas_cell;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(carried_storage_before s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(observed_commit_return en t IH ret Map Run _ Same _ (fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite<-Eq;exact My).
exact(Same x y Mx (f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C & Lu & ReadyU & Ju0).
destruct Kind as[->| ->].
2:{ pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm & _ & Bm & _);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) (proj1 Map) Visit)as Bind.
assert(Ju:creation_journal_names u log).
{ destruct Names as(J & Cap);split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(loop_jset_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv & KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A & B & L0 & Fee & St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands en u tx (proj1 Map) Visit Ts)as(dst & arg & val & _ & Slot & Tab & Arg & Value).
pose proof(modify_state_commit_journal_key en u key (proj1 Map) Key Visit)as K0.
change(has_word u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns modified_account_spec dst key val value
Mu _ _ _ Ju (proj1 Bounds) L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL & LB & BA & AT & AF).
refine(proj1(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia) ltac:(lia) ltac:(lia)(proj1 Ju)(proj2 Ju) C Eval)).
destruct Lu as(_ & (Sc & _) & _).
destruct Sc as(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(mapped_preserved _ _ _ _ Run Map)))as(Lt & Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data (proj1(proj2 Lt))).
Qed.
End Storage.
End Qz35e5.

Module Qz35e6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz3 Qz1 Qz4a Qze0 Qzc20 Qz18 Qz67 Qz2ac Qz5c Qz54 Qze1 Qz81 Qz679 Qze3 Qz159 Qzddd Qz173 Qz8f Qz17a Qz4f.
Import Qz5.
Import Qz12a8.
Import Parameters.
Open Scope N_scope.


Local Abbreviation nonce_body:=(function_body guestFn_increment_nonce).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example nonce_shape:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Below].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:
has_word s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s /\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn [eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
change(match mem_stores base [Word(x+y)%w](memaddrs s)(memory s) with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base [Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as <-;split;[reflexivity|intros a Ne].
apply(misses_words_sound a base [Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.

Import Qz2b5 Qz2ef Qz42.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key (preserves_key key 5) nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_increment_nonce_entry {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->state_frame en=state_frame s ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite nonce_shape in Run.
destruct(returning_binding_state _ _ _ _ _ nonce_body s s t ret ltac:(rewrite <-nonce_shape;apply reached_root)Run)
as(vs & body & ls & rt & value & loaded & finish & Args & Lookup & ReadAt & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Arg:forall key,has_word s(strlit "addr")key ->has_word(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in LocalKey;rewrite LocalKey in Args;injection Args as <-.
destruct(Qz2ef.unary_entry_value _ _ _ _ _ _ _ _ (proj1 nonce_callee_bindings) Lookup)as(w & E & Name & _).
injection E as <-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt eq_refl Arg (Same s (set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp & Heap & Align & Cap).
destruct(returning_sequence nonce_copy (Seq nonce_store nonce_finish) before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied (strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr & Fit & _ & Frame & HighCopy).
destruct(returning_sequence nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated & Store & Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Store))as AtFinish.
destruct(returning_sequence nonce_commit (panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved & CommitRun & End).
apply return_zero_state in End;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc & ls' & rt' & v & last & Entry & Body & Exit & Bind).
pose proof Entry as(vs' & Args' & Lookup' & Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,has_word s(strlit "addr")key ->
has_word(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:has_word updated(strlit "addr")key).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I),
(framed_sound (strlit "addr") nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:has_word updated(strlit "a")hp).
{ unfold has_word;rewrite(framed_sound _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn [nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names & Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_ & Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n heap_limit=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_ & Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _).
assert(Updated:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold heap_ptr_at;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(full_globals_sound key _ (preserves_key_sound key 5) nonce_copy (Check key In)
before copied None (path_code _ _ (proj1 Map) _ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(state_frame saved=state_frame last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated (set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.

Theorem receipt_increment_nonce_high {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u v,state_frame v=state_frame u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts";strlit "ws";strlit "journal_n"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->
(forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(receipt_increment_nonce_entry s t ret R Post Map Initial Same ReturnFrame
(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End Qz35e6.

Module Qz35e7.
Import Qz35cc Qz35af Qz35c1 Qz1ba.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qzddd Qz35e6.
Import Qz35c8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzaa2 Qz1d35 Qz4f5 Qz55 Qz54 Qz1c6c Qz31e Qz8b8 Qz2b5 Qz17c ProtectedGlobal Qz1d45 Qz709 Qz31b Qz123e Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.

Import Qz1d47 Qz1d46 Qz3310 Qz2d13 Qz330f Qz3307 Qz1e Qzde Qzd4 Qz4a Qze50 Qz150a Qze3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz35ca Qz1d1d Qz1e30 Qz1d1b Qz1d4c Qz1e2f.
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce (s t:S) ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a) ->
frame_record ev ->owns fence(w2n first-w2n fence) ->
evaluate(function_body guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f, f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(function_body guestFn_increment_nonce)s(function_body f)en ->
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) ->P en ->
evaluate(function_body f,en)=(Some(panSem.Return v),last) ->P last /\(Track en ->Track last)) ->P t /\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm (Init0 & Rows0);split;[|exact(loop_rows_same ss tt tx Rows0 (f_equal fst E)(f_equal snd E) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u /\(Track s ->Track u)).
assert(Lift:forall u v,state_frame v=state_frame u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu & Ju);split.
2:{ intros First;destruct(Ju First)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v (proj1(proj1(proj1(proj2(proj1 Pu))))) Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E) Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(receipt_increment_nonce_high s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(mapped_preserved _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_introl eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_ & _ & (h & a0 & b0 & H & Al & Cap & _) & _) & _) & _).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay & _ & Pair & Words) & (Gr & Ix) & (Cold & Cache) & Fields) & Rows0) & J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns (proj1 Gr) Region
Ptr Top (proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B (fun a Bound _=>Keep a Bound) L0 (Nm _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\index_message_separation y msg).
{ exact(registered_scan_handler_field sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B (fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm0 & Mf & End & _).
pose proof(warm_heap_unique sub h0 h H0 Ptr)as Eq0;subst h0.
exact(tx_rows_ready_low sub y tx h top Rows0 Ptr Top (proj1 Grow) Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+ split;[|split;[exact Next|split]].
* exact(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B (fun c Fit=>Keep c ltac:(lia))).
* exact(authorization_tables_frame sub y written second h top Pair Ptr Top Align Grow Dom B (fun c _ Fit=>Keep c ltac:(lia)) ltac:(lia)).
* pose proof(authorization_tables_floor sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite <- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+ split.
* refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia) ltac:(lia) ltac:(lia) _ _ Dom B (fun a Bound _=>Keep a ltac:(lia)) Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name [-> | ->];apply Keys;cbn;tauto.
* refine(transfer_fields_message_write sub y bs tx msg fence first addresses h top 48 ev owns (proj1 Gr) Region
Ptr Top (proj1 Grow) ltac:(lia) ltac:(lia) ltac:(lia) Dom B _ (fun a Bound _=>Keep a ltac:(lia)) _ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo & Up & _);change(w2n ev+280<=2965299200)in Up.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0 & J0).
destruct(Step _ (or_intror eq_refl) en last v At Inh E0 Eval)as(E1 & J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Qz35e7.

Module Qz35e8.
Import Qz3055 Qz33c4 Qz1342 Qz1321 Qz670 Qz8c5 Qzed2.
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
Import Qzd64 Qzd4 Qz1edc Qz1674 Qz4a Qzd52 Qzdcb Qz1ba Qz3212 Qz11ae Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qz22e7.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.


Import Qz34f2 Qzddd Qzf0d Qz2347 Qz1eda.

Import Qz16ea Qz1837 Qzc0c Qz184 Qzd60 Qz35ad Qz35ae Qz1e5d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_lookup (e site:S)bs tx log msg fence first hp top owns:
runtime_tables_owning e bs tx msg fence first owns ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->
lookup_kept e site bs tx msg owns ->
w2n log+journal_bytes<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
fee_links tx log e ->untouched_storage e tx fence ->
fee_links tx log site /\untouched_storage site tx fence.
Proof.
intros Group H Last Grow Bs Ts D B Low Read Below Key (Links & OldJournal) St.
pose proof Group as(h & old & fresh & warm & Layout).
pose proof Layout as(Ptr & _ & _ & BT & TF & FM & MF & FH & B0 & T0 & Block & Tr & Warm & Gr & _).
pose proof(warm_heap_unique e h hp Ptr H)as Eq;subst h.
pose proof(Read hp old fresh warm H Block Tr Warm Gr)as Rows.
split.
2:{ refine(untouched_by_frame e site tx fence St _ D (eq_trans Ts _)).
- destruct St as((addr & _ & (_ & Field) & _ & Floor & Bound) & _).
intros tab Slot;rewrite Field in Slot;injection Slot as <-.
split;[rewrite <-Field|split];unfold gas_cell;apply Low;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_ & Name & _) & _);exact Name. }
split.
- refine(payment_cold_growth e site bs tx msg fence first hp top old fresh warm owns
Layout _ Last Grow (eq_trans Bs B0) (eq_trans Ts T0) D B Links).
intros a A;apply Rows.
destruct A as[X|[X|[X|(r & b & len & I & Seg & Cell)]]];[now left|now right;left|now right;right;left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|now split].
- destruct OldJournal as(Old & n & Count & Room & Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
+ refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
* intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
destruct(journal_mutable_spec off ltac:(cbn in I|-*;tauto))as(spec & Tin & _ & Off).
destruct(row_binding_member e tx _ _ spec Tr Tin)as(xs & q & ys & Eq & (Dom & Field) & _).
assert(Slot:leaf_table_slot e tx(record_offset spec)(table_address r))by(split;[exact Dom|now rewrite Off]).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique e hp hp q r Rq (proj1 T)).
rewrite(proj2 Slot)in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg In)).
* intros i off Lt Fit;apply Record;lia.
+ exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qz35e8.

Module Qz35e9.
Import Qz35e8 Qz35cc Qz2b5 Qz1ba Qzd52 Qz17c.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qz1.
Import Qz35c9.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3310 Qz330f Qz3307 Qzde Qz4e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35c8 Qz1d8e Qz2d25 Qz2d0a Qz1d8f Qz101e.

Import Qz35c5 Qz33c4 Qz2d33 Qzf79 Qz8d6 Qz17c Qz1ef9 Qz1218 Qzf0d Qz16af Qzc0c Qz1659.
Theorem cache_authorization_setter (start head u t:S) ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0 (watch:word 64->Prop) child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start authorizations_loop head ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->written<>second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
Qz81.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(body,entry)=(o,t) ->finish_or_error o ->
heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
has_word u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n heap_limit<=w2n c) ->
frame_record child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses (fun b len=>b=key0 /\len=24) in
live entry /\tx_rows_ready entry tx ->cache_below entry written ->
(live t /\tx_rows_ready t tx) /\cache_below t written /\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Fields) & Rows0) Below.
pose proof(auth_setter_keeps_rows head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(authorization_setter_read_frame_x head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt & (Sct & Ixt) & Tbt & Kept & Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qz1218.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=function_body guestFn_htab_set)in Id;subst body.
destruct(setter_completed_return _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(setter_layout_globals _ t hp ret Me H Al Cap E)as(Gk & (stop & Ht & At & Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
pose proof(authorization_tables_floor entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_ & _ & _ & _ & _ & _ & _ & Bs & Tx & _).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(run_keeps_key _ _ (proj1 ws_pointer_after_init)(function_body guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia) ltac:(lia) (fun a K=>Kept a(or_introl K)) Read Below (proj1 Sc) Cold Cache)as(Bt & Ct & Pt).
split.
2:{ split;[exact Bt|].
intros(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns (proj1 Sc) H Ht (proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia) Read L _ Fee St).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) entry t _ (proj1 Me) E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(transfer_fields_lookup entry t bs tx msg fence first addresses hp stop child owns (proj1 Sc) H Ht (proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia) Read _ Fields).
unfold gas_cell;apply Kept;right.
destruct Fr as(Lo & Hi & _);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz35e9.

Module Qz35ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e61 Qz15bf Qzf0d Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qz2ac Qz18 Qz873 Qz874 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz81 Qze1 Qze3 Qz31e Qz4a Qz1 Qz5 Qz3 Qz159 Qz670 Qz184 Qz55 Qz123e Qz173 Qz48f Qz150a.
Import Qz1d32 Qz1d2f Qz649 Qz31f Qz318 Qzaa7.
Import Qz1e62 Qz2d1b Qz1d35.
Import Qz60c.
Import Qz616.
Open Scope N_scope.

Import Qz2d1c Qz1083 Qz61c Qz123d Qz1218 Qz35cc Qz2d0a Qz621.
Local Opaque evaluate guest_table guestAst.
Local Definition check_tail:=match function_body guestFn_validate_authorization_checks with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "get_code";strlit "is_valid_delegation"].
Local Definition code_member f:=existsb(fun k=>bool_decide(k=f))code_family.
Local Example tail_only_code:
forallb(excluded_entry foreign_code_set code_member)(functions guestAst)=true /\
excludes_site foreign_code_set code_member check_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma getter_mark_key {F} root(s u:state 64 F) field key:
extended_read_root root ->code s=guest_table ->has_word s(strlit "addr")key ->
reached root s(dispatch_set_call field)u ->has_word u(strlit "addr")key.
Proof.
intros Source C Addr Visit.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root s _ _ C
ltac:(destruct Source as[->|[->|[->| ->]]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
refine(read_key_at_site root s key C ltac:(destruct Source as[->|[->|[->| ->]]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr _ u Visit _).
destruct field;first [reflexivity|discriminate Allowed].
Qed.

Local Lemma reached_first_step {F} root(start:state 64 F) q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|eapply reached_child;eassumption].
Qed.
Lemma validation_mark_key {F}(s u:state 64 F) field key:
code s=guest_table ->has_word s(strlit "authority")key ->field<>transaction_code ->
reached(function_body guestFn_validate_authorization_checks)s(dispatch_set_call field)u ->
has_word u(strlit "addr")key.
Proof.
intros C Auth Ne Visit.
change(reached(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]check_tail)s(dispatch_set_call field)u)in Visit.
destruct(reached_first_step _ _ _ _ Visit)as[[Bad _]|(p & x & Step & Rest)];[discriminate Bad|].
pose proof(path_code _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step))as Cx.
inversion Step;subst;clear Step.
- assert(Lk:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
match goal with H:Qz81.entry_call s _ _ _ _ _|-_=>
destruct(checked_scalar_call_argument s _ _ _ _ _ _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C H Lk eq_refl eq_refl)
as(a & -> & V & K)end.
cbn[eval lookup_kvar]in V;unfold has_word in Auth;rewrite Auth in V;injection V as <-.
exact(getter_mark_key _ _ _ field key (or_intror(or_introl eq_refl)) Cx K Rest).
- pose proof(excluded_reach _ _ (proj1 tail_only_code) _ _ _ _ Cx (proj2 tail_only_code) Rest)as E.
destruct field;first [discriminate E|contradiction].
Qed.

Definition loop_key_name f:=if decide(f=strlit "validate_authorization_checks")then strlit "authority" else strlit "addr".

Theorem authorization_mark_key {F}(s u:state 64 F)f field:
writer_nowarm f=true ->List.In f loop_readers ->code s=guest_table ->
reached(bodyof f)s(dispatch_set_call field)u ->field<>transaction_code ->
f<>strlit "get_code" /\forall key,has_word s(loop_key_name f)key ->has_word u(strlit "addr")key.
Proof.
intros W Read C Visit Ne.
unfold loop_readers in Read;cbn[map List.In]in Read.
destruct Read as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- discriminate W.
- split;[discriminate|intros key A;exact(validation_mark_key s u field key C A Ne Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_account_exists)s u field key
(or_intror(or_intror(or_intror eq_refl))) C A Visit)].
- split;[discriminate|intros key A;exact(getter_mark_key (function_body guestFn_get_pre_state_account)s u field key
(or_intror(or_intror(or_introl eq_refl))) C A Visit)].
- pose proof(excluded_reach _ _ (proj1 code_set_sites_checked) _ _ _ _ C (proj2 code_set_sites_checked) Visit)as E.
destruct field;first [discriminate E|contradiction].
Qed.


Import Qz182f.
End Qz35ea.

Module Qz35eb.
Import Qz1d6e Qz15c5 Qz1010 Qze50 Qz1715.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e61 Qz15bf Qzf0d Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qz2ac Qz18 Qz873 Qz874 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz81 Qze1 Qze3 Qz31e Qz4a Qz1 Qz5 Qz3 Qz159 Qz670 Qz184 Qz55 Qz123e Qz173 Qz48f Qz150a.
Import Qz1d32 Qz1d2f Qz649 Qz31f Qz318 Qzaa7.
Import Qz1e62 Qz2d1b Qz1d35.
Import Qz60c.
Import Qz616.
Open Scope N_scope.

Import Qz2d1c Qz1083 Qz61c Qz123d Qz1218 Qz35cc Qz2d0a Qz621.
Local Opaque evaluate guest_table guestAst.

Import Qz35ea Qz123d Qz101e Qz1e2c Qz2d2a Qz1659 Qz479.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
End Qz35eb.

Module Qz35ec.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.
Theorem cache_recovery_step input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz81.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->finish_or_error o ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->live t /\tx_rows_ready t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(finish_resumes o Fin))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(authorization_layout_band_frame entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & (digits & Hp & Early) & _).
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(warm_heap_unique _ digits d Hp Hd)as ->;lia. }
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(Same:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qz35ec.

Module Qz35ed.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz35c8 Qz2d37.
Import Qz35c7 Qz165b.
Import Qz35ec Qz25b7 Qz1d74 Qz1bdf Qz1be0 Qz673 Qzf0d.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.
Theorem cache_authority_seed input ctxt s0 k(head x t:S) site (child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "recover_authority")args ->
Qz81.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in
live entry /\tx_rows_ready entry tx ->exists key,heap_ptr_at entry key /\rv=ValWord key /\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\
tx_rows_ready t tx /\runtime_tables_owning t bs tx msg fence first(with_authority owns key) /\
owned_query 20 (with_authority owns key) key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as (Final & RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp & a0 & oldb & H & Al & Cap & Grp).
destruct(recovery_cache_band input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low & High & World).
pose proof(path_code _ _ (proj1 M) _ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=recovery_body)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(path_base_address _ _ _ _ Re)(declaration_base _ _ _ D)).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L & _) & _).
change(table_address(auth_row written a0))with written in L;lia. }
destruct(recovery_heap_frontier entry t hp (Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run (finish_resumes (Some(panSem.Return rv)) I))as(top & Ht & At & Sp1 & Sp2).
pose proof(recovery_names_kept entry t _ (proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(successful_authority_at_entry_heap entry t hp rv Me H Al Cap Run Nz)as(Erv & Hz & B1 & B2).
pose proof(warm_heap_unique _ top(heap_next hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(successful_authority_region start entry t rv M(declaration_base _ _ _ D)Re Run Nz)as(gate & key2 & _ & Ek & _ & _ & _ & _ & _ & Words).
rewrite Erv in Ek;injection Ek as <-.
assert(Ex:authorization_regions_at written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(authorization_layout_with_query written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(warm_heap_unique entry h hp Ph H)in Ready.
destruct(instance_span entry hp row b0 len Ready Seg)as(_ & Le);unfold segment_apart;right;exact Le. }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) BsA BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & _).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(runtime_tables_with_key entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.
End Qz35ed.

Module Qz35ee.
Import Qz35cc Qz35ce Qz35b5 Qz35c1 Qzdef Qz8f2 Qz8c5 Qz6a5.
Import Qz35cb Qz2d34 Qz2d39.
Import Qz35c7 Qz165b.
Import Qz35c8 Qz1659.
Import Qzd62 Qz1 Qz31e.
Import Qz35ec Qz25b7 Qz1d74 Qz1bdf Qz1be0 Qz673 Qzf0d.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Import Qz1d8f Qz35ed Qz15c5 Qz1edf Qz1c6 Qz19a9 Qz123d Qz35d1 Qzd65 Qz8b7 Qz1d2f Qz874 Qz873.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start capture_authority x ->
Qz81.entry_call x(strlit "recover_authority")[auth_arg]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
frame_record child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child in

(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->gas_cell head msg 152=Word tab ->gas_cell head tab 72=Word(n2w 0) ->
gas_cell head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->finish_or_error o ->
live x /\tx_rows_ready x tx ->exists key,rv=ValWord key /\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first (with_authority owns key) written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child owns (fun p len=>p=key /\len=24) t /\tx_rows_ready t tx /\owned_query 20 (with_authority owns key) key /\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin (Old & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(destruct selection_ast as(_ & _ & ->& _);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->memory_globals y=memory_globals s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z capture_authority child [auth_arg] b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw (conj (Same x entry Mx eq_refl eq_refl eq_refl Old) Rows0))
as(key & Ptr & Erv & Recovered & RowsZ & RT & Q).
set(watch:=(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a)).
set(Ex:=fun (p:word 64)(len:N)=>p=key /\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call (mapped_preserved _ _ _ _ Run Mx) eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(mapped_preserved _ _ _ _ Run Mx).
destruct(checked_scalar_call_argument u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc) En warm_address_lookup eq_refl eq_refl)
as(arg & -> & A & K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as <-.
destruct(warm_finish_returns call t o(proj1 Mc)Eval Fin)as(ret & ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>returning_sequence _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid & SetRun & EndRun).
destruct(dispatch_set_exit warm_addresses call mid None (proj1 Mc) SetRun I)as(pb & ll & rr & v & fin & Callee & Body & ->).
destruct(account_setter_entry call warm_addresses pb ll rr (proj1 Mc) Callee)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as <-.
change(has_word call(strlit "addr")actual)in Actual;fold call in K;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(SlotHead:gas_cell call child 168=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Seed)))) by(right;left;left;reflexivity);exact TabHead. }
change(gas_cell call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as <-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:runtime_tables_owning sub bs tx msg fence first(with_authority owns key)).
{ pose proof RT as(hz & _ & _ & _ & Hz & Az & Lz & _).
destruct(runtime_group_snapshot z bs tx msg fence first hz _ RT Hz)as(os & fs & wm & _ & _ & _ & _ & Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=with_authority owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed) Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key (n2w 1) v R Mc Fr (fun b0 len H=>Inc b0 len(Sub b0 len H)) Pl Bt Link Free Full Q Dst Key Val Body (conj Init RowsZ))as (Final & RowsF).
pose proof(mapped_preserved _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm & _ & Bm & _).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own) Order Fr fin t Mf (read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun) Dm Bm Final). }
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl (set_locals(locals call)fin) t _ (proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(loop_rows_same fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry (proj1(proj1(proj1(proj2 Old)))) Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z capture_authority [auth_arg] b ls rt (Some(panSem.Return rv)) bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region) Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE)))) InitJ)as(A & B & L & Fee & St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT (Inc _ _ Own) eq_refl eq_refl eq_refl Fee St)as(Fs & Ss).
assert(MsgSlot:gas_cell sub msg 152=Word tab).
{ unfold gas_cell;rewrite(proj2(proj2(proj2(proj1 Init)))) by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None (Build_record_table 152 20 24 4) tab key (n2w 1) v
Full ltac:(now left) I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own) I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff & Sf).
exact(same_journal bs msg tx log fence first R L fin t (proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own) Read Dm Bm Ff Sf).
Qed.
End Qz35ee.

Module Qz35ef.
Import Qz35b9 Qz35af Qz34f2 Qz35ad Qzd52 Qz1ba Qzcee.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d37.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz1e2c Qz1e20.
Import Qz2b5 Qz450 Qz23 Qz1ee4.
Import Qz3b4 Qz55 Qz6b4 Qz60f.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Import Qz1e63 Qz1e68 Qz1e5e Qzc08 Qzc06.
Local Opaque evaluate guest_table guestAst.

Import Qz2e0e Qz1e68 Qz1e73 Qz2e0f.

Import Qz3310 Qz330e Qz3303 Qz1c54 Qz17ef Qzdf7 Qz621 Qz1d48 Qzd08 Qz8af Qz36d Qzde Qz4f Qz2e2f Qz1e63 Qz1631.
Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Import Qz35ca Qz187b Qz1d34 Qz1d6e Qz1d1d Qz1e2f Qz35cc.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower (head after depth entry t:S) (child:word 64) r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after child ->
reached process_child_tail after depth_prepare depth ->memory_globals depth=memory_globals after ->
reached depth_prepare depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->launch_flow r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address child msg tab a) child addresses Ex in
live entry /\tx_rows_ready entry tx ->(live t /\tx_rows_ready t tx) /\
(owns (block_key_address bs) 64 ->w2n bs+80<=w2n(block_key_address bs) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log entry ->untouched_storage entry tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros D start U Pa Origin Root (Fr & _ & rec0 & Cur & Ahead) At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay & (Sc & Ix) & Tb & Wt) & _ & (Cold & Cache) & Q & Link & Src & Dst) & Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(witness_flow_return entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(authorization_tables_floor entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w & item & owner & bytes & _ & _ & _ & _ & Work & Place & Live0 & _).
destruct Work as(Front & _ & _ & nib0 & Nib & NibEarly).
assert(Order:input_nibble_order start w)by(intros z Name;rewrite Nib in Name;injection Name as <-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry w D Origin
(reached_trans _ _ _ _ _ _ At Rel) Order)as(nib & Bound & Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry pl D Origin
(reached_trans _ _ _ _ _ _ At Rel) Npl)as(nib1 & Name1 & GapPl).
rewrite Bound in Name1;injection Name1 as <-.
pose proof Live0 as(h0 & Ptr & _ & _ & _ & Name & (_ & Slot) & _ & Room & _).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_ & _ & _ & a & _ & _ & _ & _ & Value & Span & _).
unfold gas_cell in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(account_witness_registered_owned input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia) ltac:(lia) ltac:(lia) U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top & _ & _ & _ & Ht & Atop & Sp2 & _).
destruct(returning_marked_heap_floor after_block_read entry t (w2n hp) v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap))) Run)as(next & Hn & Grow).
unfold heap_ptr_at in Ht;rewrite Ht in Hn;injection Hn as <-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm & _ & Bm & _).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)after_block_read Check entry t _ Code Run). }
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (after_block_read,entry) Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(witness_word_kept entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qz17c.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns (block_key_address bs) (w2n pl)
ltac:(lia) BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm (fun a Lw Hi _=>Band a Lw Hi) LogTx
(run_keeps_key _ _ (proj1 Check)(after_block_read,entry) Code (proj2 Check) _ _ Run) Fee St);
apply Names;cbn;tauto. }
destruct(reached_depth_record_order _ depth (proj1 M) To)as(_ & rec & Record & Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as <-.
destruct(depth_witness_order depth entry _ (path_code _ _ (proj1 M) _ _ To)Order0 Rel)as(fp & sp & Fp & Spp & Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(reached_witness_high_cell input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia) H Cap Spp ltac:(lia) U Pa Cut Bound ltac:(lia) Run). }
destruct(authorization_layout_band_frame_ex entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>lookup_cells_above_block entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia) ltac:(lia) BsW Ord Names Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Lt & Ixt).
pose proof Lt as(ht & at0 & bt0 & Xt & _ & _ & _ & _ & _ & _ & _ & RCt & _).
pose proof(registered_scan_with_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(tx_rows_ready_band entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia) Dm Bm (fun a Lo Hi=>Band a ltac:(lia) Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(authorization_tables_frame entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower process_child_tail after msg packet after_block_read entry a D Origin
(reached_trans _ _ _ _ _ _ At Rel) NibA)as(na & Na & GapA).
rewrite Bound in Na;injection Na as <-;apply Keep;lia. }
destruct(authorization_words_outside child msg tab hp pl bo a Fr ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a.
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names (strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+ exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2) Dm Bm (Names _ (or_introl eq_refl)) Ts World Name Below RT Cold Cache)).
+ destruct(regular_rows_older entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts (fun a Lo Hi=>Band a ltac:(lia) Hi))as(Storage & Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(raise_account_row t tx hp top Rows Sp1))))|].
split.
* unfold gas_cell in *;rewrite High;[exact Link|].
destruct Fr as(Lo & Hi & _);change(w2n child+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* assert(SameJ:forall j,j<=168 ->gas_cell t msg j=gas_cell entry msg j).
{ intros j Hj;unfold gas_cell;apply Band;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Qz35ef.

Module Qz35f0.
Import Qz34f2 Qz35ad Qz35af Qz35c1 Qzd52 Qz1ba Qz8f2.
Import Qz35b9.
Import Qz35cb Qz2d34 Qz2d35 Qz2d39 Qz2d5f.
Import Qz2d52.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Qz17c.
Import Qz31e.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.

Import Qz1e6b Qz1659 Qz182f Qz1c09 Qz1f0a Qz20d6 Qz1f38 Qz1ef9 Qz3305 Qz3218 Qz3302 Qz21ab Qzc54 Qz17c Qz1e6f Qz1e73 Qz165b Qzc0d.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qz3306 Qz2e0e Qz1d2a Qz1e61 Qz23 Qz11c8 Qz1631 Qz5d5 Qz1e.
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
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8c5 Qzc0c Qz670 Qzc08 Qz6a5 Qz1 Qz159.
Import Qz1e5d Qzed2 Qzd60 Qz10e4 Qzc09.

Import Qz3310 Qz330e Qz330f Qz16b0 Qz1e11 Qzdf7 Qz2e2f Qz1e5e Qzc06 Qzde Qz4f.
Import Qz1e15 Qz3311 Qz1d47 Qz1d2f Qz31e Qz477 Qz8d7 Qz1d46.
Import Qz331a Qz35ca Qz35cc Qz2d17 Qz1d1d Qz1e2f Qz1eda Qz1783 Qz1d4c Qz1e20 Qz1d1b Qzab0 Qz1e2c.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) ev addresses Ex u /\tx_rows_ready u tx).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).


Theorem authorization_key_write (s t:S):
mapped s ->frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around (((Lay & (Sc & Ix) & Tb & Wt) & Seed) & Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp & a0 & b0 & H & Al & Cap & Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1 & _ & _ & _ & H1 & _ & _ & L1 & L2 & L3 & L4 & L5 & Gbs & Gts & _).
pose proof(warm_heap_unique s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(block_key_address bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(block_key_address bs))by(apply block_key_above_record;lia).
assert(Hi:w2n(block_key_address bs)+64<=w2n tx)by lia.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Gl).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(authorization_layout_hole_frame_ex s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(block_key_address bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>lookup_cells_avoid_hole s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt & Ixt).
split;[|exact(tx_rows_ready_hole_below s t bs tx msg fence first owns (block_key_address bs) 64 hp hp RT OwnKb Hi ltac:(lia) Rows0 H Ht (N.le_refl _) Dm Bm (fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(authorization_tables_frame s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA & SpA & DigA & NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(authorization_tables_floor s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+ destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct Inside;lia.
+ subst a;right;destruct Fr as(Low & High & _);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
+ subst a;rewrite frame_slot_offset by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower (body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
launch_flow o ->lower<=clock t ->P u ->P t /\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call (dispatch_set_call tab) u ->
calls_here (dispatch_set_call tab) (strlit "htab_set") xs ->
Qz81.entry_call u (strlit "htab_set") xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t /\(Track sub ->Track t)).

Theorem loop_key_sites lower (origin:S) body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(block_key_address bs)) ->
reached deleg_body origin body call ->mapped call ->
frame_record ev ->(forall b len,base b len ->owns b len) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(block_key_address bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address ev msg tab a) addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab (Read & SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> & dst & ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name & In & Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 M0) (eq_refl:keeps_key sk_key after_init_name deleg_body=true)
(reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args p ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range en z (block_key_address bs) v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & B & _).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey & KeyLog & Before & Fee & St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns (block_key_address bs) 0 (N.le_0_l _) BsKey KeyLog
_ _ (proj1(proj1(proj1(proj2(proj1 Seed))))) Ptr Top (N.le_refl _) ltac:(now rewrite G) ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G) Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply message_prefix_region.
- intros;apply W;lia.
Qed.
End Storage.
End Qz35f0.

Module Qz35f1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze03 Qzd78 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Import Qz1e0f Qz1e13 Qz873 Qz1d2f Qz1e14 Qz1631 Qz44f Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qz173 Qz621 Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz479 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32 Qzd62.
Import Qzde Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qze01 Qz477 Qz149.
Import Qz1e2c Qz1e30 Qz1d1d Qz1d6f.
Import Qzcf7 Qz17b Qz17c.
Import Qz1e2f.
Import Qz2d37 Qz2d38.
Import Qz1e5d.
Import Qz2d34 Qz2d35 Qz2d39 Qz2d3d Qz2d47 Qz2d48.
Open Scope N_scope.

(* AuthorizationFeeInvocation with the authorization layout extra region generalized to Ex. *)
Lemma authorization_fee_apart_rd frame msg tab pl bo a i:
frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->
List.In i [64;72;184;192] ->a<>(frame+n2w i)%w.
Proof.
intros (Lo & Hi & Al) Pl Bo Msg Tab At I EQ;apply(f_equal w2n)in EQ.
change(w2n frame+280<=2965299200)in Hi.
assert(Small:i<=192 /\i<>168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];split;lia).
rewrite(frame_slot_offset frame i)in EQ by(change(dimword 64)with 18446744073709551616;lia).
destruct At as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
1:destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
1:destruct Inside;lia.
all:subst a;rewrite frame_slot_offset in EQ by(unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem authorization_fee_invocation_rd {F}{Ex:word 64->N->Prop}(x head t:state 64 F) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab:
let bytes:=w2n packet_end-w2n packet in
let layout:=fun s=>authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex in
let call:=set_locals ls(dec_clock x)in
let live:=fun u=> (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg) /\
authorization_tables u written second /\forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory u a=memory head a in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz81.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->layout call /\live call ->layout t /\live t.
Proof.
intros bytes layout call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (Layout & Gr & Pair & Words).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns call t hp hp _ Layout (proj2 Gr) M Ptr Top A (conj(N.le_refl _)Cap) _ D B Low).
intros k InK;exact(G k(or_intror InK)).
- exact(registered_scan_message_field call t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top A (conj(N.le_refl _)Cap)
(fun k InK=>G k(or_intror InK)) D B (fun a Bound _=>Low a Bound)).
- split;[exact(authorization_tables_frame call t written second hp hp Pair Ptr Top A (conj(N.le_refl _)Cap)D B (fun a _ H=>Low a H)Order)|].
intros a At;rewrite <- (Words a At);apply Word;intros i;exact(authorization_fee_apart_rd _ _ _ _ _ _ _ Fr Pl Bo Msg Tab At).
Qed.
End Qz35f1.

Module Qz35f2.
Import Qz35b9 Qz35af Qz34f2 Qz35ad Qzd52 Qz1ba Qzcee.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qz35f1.
Import Qz35c7 Qz165b.
Import Qz35c8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e0f Qz1e13 Qz873 Qz1d2f Qz1e14 Qz1631 Qz44f Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qz173 Qz621 Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz479 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32 Qzd62.
Import Qzde Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qze01 Qz477 Qz149.

Import Qz1e2c Qz1e30 Qz1d1d Qz1d6f.

Import Qzcf7 Qz17b Qz17c.

Import Qz35ca Qz3310 Qz3307 Qz330f Qz2025 Qz4f5 Qz86.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qz86.global_env F (arithmetic_reader 12)).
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



Lemma cache_loop_fee (x head t:S) f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses (Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a) frame addresses Ex in
mapped x ->active_child x frame ->frame_record frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->fee_entry f=true ->Qz81.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call /\tx_rows_ready call tx ->(live t /\tx_rows_ready t tx) /\
(w2n log+journal_bytes<=w2n tx ->fee_links tx log call ->untouched_storage call tx fence ->
fee_links tx log t /\untouched_storage t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run ((Inv & Gr & (Cold & Cache) & Fields) & Rows0).
destruct Inv as(Lay & Scan & Tabs & Watch).
assert(Old:forall a,wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->memory call a=memory head a).
{ intros a [L|R];apply Watch;[left;now left|now right]. }
pose proof(authorization_fee_invocation_rd x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run (conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r (proj1 M) Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _ & Tx & Fm & Mf & End & _).
pose proof(dispatch_fee_names x t _ _ _ _ _ _ (proj1 M) Fee Enter Run)as G.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Word:forall a,(forall i,List.In i [64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(run_memory_cell body call a (proj1 M)(separated_fee_writes x _ _ _ _ _ frame a (proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo & Hi & _);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns (proj1(proj1 Gr)) Own Ptr Top
(N.le_refl _) _ _ D B (fun a Fit _=>Low a Fit) LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(tx_rows_ready_low call t tx hp hp Rows0 Ptr Top (N.le_refl _) D B ltac:(lia) Low)].
split.
{ destruct After as(A0 & S0 & T0 & K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA & _)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0 & _ & _ & _ & H0 & _ & _ & B0 & B1 & B2 & B3 & B4 & _).
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A (conj(N.le_refl _)Cap) ltac:(lia) ltac:(lia) ltac:(lia) _ _ D B _ Cold Cache).
+ now rewrite Globals.
+ intros;now rewrite Globals.
+ intros;now apply Low.
- refine(transfer_fields_message_write call t bs tx msg fence first addresses hp hp 48 frame owns (proj1(proj1 Gr)) Own
Ptr Top (N.le_refl _) ltac:(lia) ltac:(lia) ltac:(lia) D B _ _ _ Fields).
+ now rewrite Globals.
+ intros;now apply Low.
+ apply Word;exact(message_outside_fee_words frame Fr).
Qed.
End Qz35f2.

Module Qz35f3.
Import Qz35bd Qz35bf Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149 Qz54.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz332b Qze50.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3319 Qz1d2f.
Import Qz331a Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz330d Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz330b Qz3328 Qz3302 Qz3218.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1e.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop (after:S) frame:
mapped start ->reached Qz1e.entry_call start process_child_tail after ->
frame_record frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->message_warm_handle after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient (tab & Target & Floor & MsgB & TabB) (w & Ev & Slot & Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) To)as Md.
pose proof(eq_trans(delegation_entry_memory depth x site args (proj1 Md)Visit Here) Eq)as Copy.
assert(Same:memory_globals call=memory_globals after)by exact Copy.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof(entry_reached depth_prepare depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ Md Visit)) Fn Look)as Shape;subst body.
assert(Rd:eval call authorization_msg=Some(ValWord msg)).
{ apply(frame_slot_read call frame 112 msg Active (scalar_frame_access call frame 112 Mc Rec ltac:(lia) eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:ordinary_recipient_cells call msg bs).
{ destruct Recipient as(ptr & L & H & A & B);exists ptr;unfold gas_cell in *;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=preparation_outcome raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[finish_or_error]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised & ret & ->).
destruct(authorization_loop_cut call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet)msg fence first owns
Mc (proj1 Live) Region Rd Rc Eval)as(written & second & upper & head & last & te & ben & auths & count & r & H & Base & Order & St & New & Sg & Fg & Site & Run & Good & Clock & End & Tv & Bv & A & Nn & Wr & Sf & Msg & Tenv & Benv & Auths & Count & I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)).
{ unfold gas_cell in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same (ex_intro _ depth(conj To(conj Eq Inside))) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia) Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final & Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(mapped_preserved _ head _ _ Run (path_mapped _ _ _ _ Mc Site)) (f_equal (@globals _ _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End) _ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal (@memory _ _) End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as <-.
destruct Fg as(_ & _ & _ & _ & Before).
destruct(proj1(proj1(proj1 Live)))as(hp & os & fs & wm & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal (@memory _ _) End:memory y=memory last),(Words a Hit).
apply Before;exact(authorization_words_outside frame msg tab written pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_intror Hit)).
Qed.
End Tail.
End Qz35f3.

Module Qz35f4.
Import Qz31f.
Import Qzd62 Qz1 Qz31e.
Import Qz35ec Qz25b7 Qz1d74 Qz1bdf Qz1be0 Qz673 Qzf0d.
Import Qzc08.
Import Qz23 Qz18 Qz479 Qze50.
Import Qz4f Qz150a Qzde.
Import Qz5 Qz55 Qz3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz450 Qz17c Qz18 Qz1e Qze1 Qz81 Qz31e Qze3 Qz2ac Qz159 Qz473 Qz1ee2 Qz3ab Qz44f Qz17b Qz1dac Qz1be0 Qzab0 Qz477 Qz36d Qz1218.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz624 Qz625 Qz11c7 Qz889 Qz318 Qzd2a Qz35ca Qz3310 Qz3303 Qz3302 Qz330e Qz2e2f Qz11c8 Qz1c09 Qz1f38 Qz1e2c.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35cd Qz1ee4 Qz1ee5 Qz1ede Qz1d73 Qz1956 Qzf0d Qz16af Qz1785 Qz1d1d Qz1e2f Qz1d34 Qz4a Qz1d2a Qz140e Qz1e20 Qz670 Qzd4 Qz1eda Qz1783 Qzc09 Qzc06 Qz3218 Qz11ce Qzd5d.

Import Qz1d8f Qz35ed Qz15c5 Qz1edf Qz1c6 Qz19a9 Qz123d Qz35d1 Qzd65 Qz8b7 Qz1d2f Qz874 Qz873.

Import Qz2d0c Qz1d94 Qz1010 Qz32a Qzfbb Qz1d95.
Local Definition check_site(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "validate_authorization_checks")
|panLang.Call _ f _=>bool_decide(f=strlit "validate_authorization_checks")
|_=>false end.
Local Example check_parent:collect_sites(immediate_mark check_site)capture_authority=[Seq recovery_warm check_after_warm].
Proof. vm_compute;reflexivity. Qed.

Theorem validate_from_capture {F}(sc u:state 64 F) q args:
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
args=[auth_arg;Var Local(strlit "rec")] /\
exists p ls rt rv z b loc sh v t,
Qz81.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt /\
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) /\rv<>ValWord(n2w 0) /\
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w /\
Qz81.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh /\
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) /\u=set_locals(locals w)t.
Proof.
intros Path Here.
assert(Mark:check_site q=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(ProofBatch0086.Qz1d94.singleton_parent check_site capture_authority sc q u _ eq_refl check_parent Path Mark)as(w & Prefix & Edge).
inversion Edge;subst;clear Edge;[discriminate Mark|].
destruct Here as[_ <-];split;[reflexivity|].
assert(At:lreach capture_authority sc recovery_warm w)by(eapply lrs;[exact Prefix|apply l_seql]).
destruct(capture_warm_origin sc w recovery_warm [Var Local(strlit "rec")] At (conj eq_refl eq_refl))
as(ls & p & rt & rv & z & E & Run & W & _ & Nz).
match goal with H:evaluate(recovery_warm,_)=(None,_)|-_=>
destruct(call_none _ _ _ _ H)as(b & loc & sh & v & t & En & Eval & EndRun)end.
subst w.
exists p,ls,rt,rv,z,b,loc,sh,v,t;exact(conj E(conj Run(conj Nz(conj At(conj En(conj Eval EndRun)))))).
Qed.
End Qz35f4.

Module Qz35f5.
Import panProps.
Import Qz4f5 Qz56.
Import Qz1d6e Qz15c5 Qz1010 Qze50 Qz1715.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e61 Qz15bf Qzf0d Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qz2ac Qz18 Qz873 Qz874 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz81 Qze1 Qze3 Qz31e Qz4a Qz1 Qz5 Qz3 Qz159 Qz670 Qz184 Qz55 Qz123e Qz173 Qz48f Qz150a.
Import Qz1d32 Qz1d2f Qz649 Qz31f Qz318 Qzaa7.
Import Qz1e62 Qz2d1b Qz1d35.
Import Qz60c.
Import Qz616.
Open Scope N_scope.

Import Qz2d1c Qz1083 Qz61c Qz123d Qz1218 Qz35cc Qz2d0a Qz621.
Local Opaque evaluate guest_table guestAst.

Import Qz35ea Qz123d Qz101e Qz1e2c Qz2d2a Qz1659 Qz479.
Local Example loop_authority_arguments:
allcalls(strlit "account_exists")authorizations_loop=[[Var Local(strlit "authority")]] /\
allcalls(strlit "get_pre_state_account")authorizations_loop=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.

Lemma body_query_argument {F}(head u:state 64 F)q f xs b ls rt key:
(f=strlit "account_exists" \/f=strlit "get_pre_state_account") ->
mapped u ->lreach authorizations_loop head q u ->calls_here q f xs ->
Qz81.entry_call u f xs b ls rt ->has_word u(strlit "authority")key ->
has_word(set_locals ls(dec_clock u))(loop_key_name f)key.
Proof.
intros Which Mu Path Here Enter Auth.
pose proof(allcalls_reach f _ _ _ _ xs Path Here)as InA.
destruct loop_authority_arguments as(A1 & A2);destruct getter_lookups as(L1 & L2).
unfold has_word in Auth.
destruct Which as[->| ->].
+ rewrite A1 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "account_exists")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L1 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
+ rewrite A2 in InA;destruct InA as[<-|[]].
destruct(checked_scalar_call_argument u(strlit "get_pre_state_account")_ b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))(proj1 Mu)Enter L2 eq_refl eq_refl)as(w & _ & V & K).
cbn[eval lookup_kvar]in V;rewrite Auth in V;injection V as <-;exact K.
Qed.

Import Qz2d0d Qz2d0c Qz1e56 Qz1d8f Qz35f4 Qz1d74 Qz55 Qz2d0a Qz477 Qz473 Qz1d8e Qz8b8 Qz1715 Qz40 Qz123d.
Theorem capture_leaf_calls {F}(head s t:state 64 F) o lower(P:state 64 F->Prop):
mapped s ->lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q f xs u b ls rt o t,(f=strlit "recover_authority" \/f=strlit "validate_authorization_checks") ->lreach authorizations_loop head q u ->lreach capture_authority s q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->P call ->P t) ->
(forall ls1 body1 rt1 rv z b ls rt o' t',
Qz81.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals s)z) in
(exists q,lreach capture_authority s q u) ->Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->P s ->P(set_locals ls(dec_clock u)) ->P t') ->
P s ->P t.
Proof.
intros M Lc Run Flow Time Same Writer WarmStep Ps.
refine(mapped_lexical_check capture_authority s P pure_statement selector_writer M Same _ _ capture_selector_quote o t Ps Run Flow).
- intros q Pure x o0 z Path Live E Good;pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z Mx(arithmetic_read_only_sound no_reads no_reads_sound q Pure x z o0(proj1 Mx)E)D B Live).
- intros q f xs Write Here x body ls rt o0 z Path Live En E Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mx.
assert(Pc:P(set_locals ls(dec_clock x)))by exact(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Live).
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Path)Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite Run,E in Later;cbn[snd]in Later.
pose proof(join_lexical_paths _ _ _ _ _ _ Lc Path)as Lq.
destruct(selector_writer_cases f Write)as[-> |[-> | ->]].
+ exact(Writer q(strlit "recover_authority") xs x body ls rt o0 z (or_introl eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
+ destruct(capture_warm_origin s x q xs Path Here)as(ls1 & body1 & rt1 & rv & z1 & Enr & Er & -> & -> & Nz).
exact(WarmStep ls1 body1 rt1 rv z1 body ls rt o0 z Enr Er Nz(ex_intro _ q Path)En E Good Ps Pc).
+ exact(Writer q(strlit "validate_authorization_checks") xs x body ls rt o0 z (or_intror eq_refl)Lq Path Here En E Good ltac:(lia)Pc).
Qed.

Theorem validation_entry {F}(sc u:state 64 F) q args fn ll shape (owns:word 64->N->Prop) (P:word 64->state 64 F->Prop):
mapped u ->lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")args ->
Qz81.entry_call u(strlit "validate_authorization_checks")args fn ll shape ->
(forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P key x ->P key y) ->
(forall p ls rt rv z b loc sh v t,
Qz81.entry_call sc(strlit "recover_authority")[auth_arg]p ls rt ->
evaluate(p,set_locals ls(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let w:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
lreach capture_authority sc recovery_warm w ->
Qz81.entry_call w(strlit "warm_address")[Var Local(strlit "rec")]b loc sh ->
evaluate(b,set_locals loc(dec_clock w))=(Some(panSem.Return v),t) ->
exists key,rv=ValWord key /\P key t /\
owned_query 20(with_authority owns key)key) ->
let entry:=set_locals ll(dec_clock u) in
exists key,has_word u(strlit "rec")key /\has_word entry (strlit "authority")key /\
P key entry /\owned_query 20(with_authority owns key)key.
Proof.
intros Mu Path Here Enter Same Warm entry.
destruct(validate_from_capture sc u q args Path Here)as(-> & p & ls & rt & rv & z & b & loc & sh & v & t & Enr & Er & Nz & At & En & Run & EndRun).
destruct(Warm p ls rt rv z b loc sh v t Enr Er Nz At En Run)as(key & Erv & Pt & Q).
assert(Fv:FLOOKUP guest_table(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(function_body guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument u _ _ fn ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mu)Enter Fv eq_refl eq_refl)as(arg & _ & A & K).
assert(Rec:has_word u(strlit "rec")key).
{ unfold has_word;rewrite EndRun;cbn[set_locals set_var locals];now rewrite FLOOKUP_UPDATE,Erv. }
cbn[eval lookup_kvar]in A;unfold has_word in Rec;rewrite Rec in A;injection A as <-.
subst u;exists key;exact(conj Rec(conj K(conj(Same key t entry Mu eq_refl eq_refl eq_refl Pt)Q))).
Qed.
End Qz35f5.

Module Qz35f6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1019 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d6e Qze0 Qz144e Qz1d8d Qz173 Qz31e Qz1715.

Import Qz1d8e Qz40 Qz1c Qz19d2 Qz493 Qz2d2 Qz1262 Qz3 Qz18 Qz2ac Qz5 Qz4a Qz54 Qz1bdf Qz1be0 Qz662 Qz670.
Import SourceSemantics Parameters.

Import Qz1d8f Qz55 Qz479 Qz8b8 Qz123d Qzd4 Qz31e.
Open Scope N_scope.

(* The assignment and local scope exits after an accepted check do not
   touch any data used by the caller's table reservation. *)
Theorem selected_validation {F}(s t:state 64 F)key0:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key0 ->key0<>n2w 0 ->
lreach selection_test s capture_authority s /\
exists check fn ll shape ok y,
lreach capture_authority s check_after_warm check /\
Qz81.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape /\
has_word check(strlit "rec")key0 /\
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) /\
memory_globals t=memory_globals y /\memaddrs t=memaddrs y /\be t=be y /\clock t<=clock y.
Proof.
intros Ms Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & Dd & E & G).
assert(Diff:s<>t)by(intros <-;unfold has_word in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
pose proof Run as Run0.
rewrite A in Run;destruct(changed_guard _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(changed_guard _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach selection_test s capture_authority s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(normal_bind_clock _ _ _ _ _ s t Capture)as Tick.
pose proof Capture as Capture0.
destruct(normal_bind _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as E1 _ E3;subst body rt|discriminate].
assert(Enr:Qz81.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One)by(exists vs;auto).
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Tail0.
unfold has_word in Chosen;rewrite leave_local_other in Chosen by discriminate.
assert(MidZero:has_word mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold has_word in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite Dd in Tail;destruct(changed_guard _ _ _ _ Tail Diff2)as(Edge3 & Sequence).
destruct(sequence_normal_parts _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall kk,FLOOKUP(locals check)kk=FLOOKUP(locals mid)kk).
{ intro kk;exact(keeps_local_sound kk (recovery_warm,mid) eq_refl _ _ Warm (or_introl eq_refl)). }
pose proof Checked as Checked0.
rewrite E in Checked;pose proof(normal_bind_clock _ _ _ _ _ check _ Checked)as Tick2.
destruct(normal_bind _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & Args2 & Look2 & RunV & Accept & ->).
rewrite leave_local_other in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:has_word last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold has_word in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(changed_guard _ _ _ _ Accept Diff3)as(_ & Assign).
pose proof Assign as Assign0.
destruct(local_assignment _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
split;[exact Path|].
exists check,fn,ll,shape,ok,y.
assert(At:lreach capture_authority s recovered_test mid).
{ eapply lrs;[apply lr0|rewrite C;exact(l_cont _ _ _ _ _ s _ _ _ _ _ Enr Recover eq_refl eq_refl)]. }
split.
- rewrite Dd in At;eapply lrs;[eapply lrs;[exact At|exact Edge3]|apply l_seqr;exact Warm].
- split;[exists vv;auto|].
split;[unfold has_word;rewrite Keep;exact Rec|].
split;[exact RunV|].
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ At))as Mm.
pose proof(mapped_preserved _ _ _ _ Warm Mm)as Mc.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ RunV Mc).
assert(Ml:mapped last)by exact My.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Assign Local(strlit "authority")(Var Local(strlit "rec")))eq_refl last fin _(proj1 Ml)Assign0)as Df.
destruct(evaluate_invariants _ _ _ _ Assign0)as(Dfm & _ & Bfm & _).
pose proof(evaluate_clock _ _ _ _ Assign0)as Time.
exact(conj Df(conj Dfm(conj Bfm Time))).
Qed.
End Qz35f6.

Module Qz35f7.
Import Qz35f6 Qz1d74.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1019 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d6e Qze0 Qz144e Qz1d8d Qz173 Qz31e Qz1715.

Import Qz1d8e Qz40 Qz1c Qz19d2 Qz493 Qz2d2 Qz1262 Qz3 Qz18 Qz2ac Qz5 Qz4a Qz54 Qz1bdf Qz1be0 Qz662 Qz670.
Import SourceSemantics Parameters.

Import Qz1d8f Qz55 Qz479 Qz8b8 Qz123d Qzd4 Qz31e.
Open Scope N_scope.


Import Qz2d23 Qz2d21 Qz2d22 Qz477 Qz122f Qzf0d Qz1659 Qz673.
Lemma guard_or_same {F} g body(s t:state 64 F)o:
evaluate(If g body Skip,s)=(o,t) ->
s=t \/lchild(If g body Skip)s body s /\evaluate(body,s)=(o,t).
Proof.
intros Run;destruct(if_cases _ _ _ _ _ _ Run)as[(w & V & E)|(_ & ->)];[|now left].
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- right;exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as _ Eq;exact(or_introl Eq).
Qed.

(* Restrict the larger reservation to the selected body. Failed checks,
   skipped guards and exceptional exits need only the ordinary invariant. *)
Theorem run_reserved_selection {F}(head last:state 64 F)r(P:state 64 F->Prop)lower
(owns:word 64->N->Prop)(Ext:word 64->state 64 F->Prop):
mapped head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall s o t,lreach authorizations_loop head capture_authority s ->
evaluate(capture_authority,s)=(o,t) ->launch_flow o ->lower<=clock t ->P s ->P t) ->
(forall s check fn ll shape ok y key,
lreach authorizations_loop head capture_authority s ->P s ->
lreach capture_authority s check_after_warm check ->
Qz81.entry_call check(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]fn ll shape ->
has_word check(strlit "rec")key ->key<>n2w 0 ->
evaluate(fn,set_locals ll(dec_clock check))=(Some(panSem.Return ok),y) ->lower<=clock y ->
Ext key y /\owned_query 20(with_authority owns key)key) ->
(forall key s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->mapped s ->Ext key s ->Ext key t) ->
(forall m key o y,lreach authorizations_loop head valid_authority_body m ->
has_word m(strlit "authority")key ->key<>n2w 0 ->
Ext key m ->owned_query 20(with_authority owns key)key ->
evaluate(valid_authority_body,m)=(o,y) ->launch_flow o ->lower<=clock y ->P m ->P y) ->
P head ->P last.
Proof.
intros Mh Run Flow Cut Same Capture Post Carry Body Init.
refine(run_authorization_site head last r P lower Mh Run Flow Cut Same _ Init).
intros s o t Lex Site Out Time Ps.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex))as Ms.
destruct selection_shapes as(_ & _ & _ & _ & Shape & _).
pose proof Lex as L;rewrite Shape in L.
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Test.
assert(Keep:forall m z,evaluate(selection_test,s)=(z,m) ->launch_flow z ->lower<=clock m ->P m).
{ intros m z E Fin T;destruct selection_ast as(A & B & _).
rewrite A in E,Test;destruct(guard_or_same _ _ _ _ _ E)as[<-|(Edge & E1)];[exact Ps|].
pose proof(lrs _ _ _ _ _ _ Test Edge)as Next.
rewrite B in E1,Next;destruct(guard_or_same _ _ _ _ _ E1)as[<-|(Edge2 & E2)];[exact Ps|].
exact(Capture s z m (lrs _ _ _ _ _ _ Next Edge2)E2 Fin T Ps). }
refine(selection_site_step s t o P lower Ms Same _ _ _ Site Out Time Ps).
- intros z m E Fin T _;exact(Keep m _ E Fin T).
- intros m E T _;exact(Keep m None E Logic.I T).
- intros m key z y Sel K Nz Pm Ev Fin Lo.
pose proof(evaluate_clock _ _ _ _ Ev)as Cm;change(clock y<=clock m)in Cm.
pose proof(selection_site_zero head s(proj1 Mh)Lex)as Zero.
destruct(selected_validation s m key Ms Zero Sel K Nz)
as(At & check & fn & ll & shape & ok & v & Path & En & Rec & Eval & Eq & Dom & Byte & TimeV).
destruct(Post s check fn ll shape ok v key(join_lexical_paths _ _ _ _ _ _ Test At)Ps Path En Rec Nz Eval ltac:(lia))as(Hv & Q).
pose proof(path_mapped _ _ _ _ Ms(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ At Path)))as Mc.
pose proof(Carry key v m Eq Dom Byte(mapped_preserved _ _ _ _ Eval Mc)Hv)as Hm.
assert(Guard:eval m valid_authority_guard=Some(ValWord(n2w 1))).
{ rewrite(authority_guard_value m key K);destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Sel))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
exact(Body m key z y (lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard))K Nz Hm Q Ev Fin Lo Pm).
Qed.
End Qz35f7.

Module Qz35f8.
Import Qz35cc Qz35af Qz35c1 Qz1ba.
Import Qz35cb Qz2d34 Qz2d35 Qz1eda.
Import Qz35c9.
Import Qzd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.

Import Qz1e30 Qz3310 Qz330f Qz3307 Qzde Qz4e8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz35c8 Qz1d8e Qz2d25 Qz2d0a Qz1d8f Qz101e Qz1659.
Local Example accepted_calls:
allcalls(strlit "recover_authority")valid_authority_body=[] /\
allcalls(strlit "validate_authorization_checks")valid_authority_body=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context (start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv (s:S):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex /\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg) /\
authorization_tables s written second /\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u /\tx_rows_ready u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:frame_record ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run (m last:S) r:
mapped start ->reached Qz1e.entry_call start authorizations_loop head ->
lreach authorizations_loop head valid_authority_body m ->
evaluate(valid_authority_body,m)=(r,last) ->launch_flow r ->lower<=clock last ->
(forall q f xs u b ls rt o t,writer_nowarm f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->live call ->live t /\(Track call ->Track t)) ->
live m ->live last /\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x /\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B ((Ls & Rs) & J0);split.
2:{ intros First;destruct(J0 First)as(A & C & L & Fee & St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t (proj1(proj1(proj1(proj2 Ls)))) owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(loop_rows_same s t tx Rs (f_equal fst Eq)(f_equal snd Eq) D B)). }
assert(Step:forall q f xs u b ls rt o t,writer_nowarm f=true ->
lreach valid_authority_body m q u ->
calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u) in
evaluate(b,call)=(o,t) ->finish_or_error o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut (Old & J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post & J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,alloc_code_mark q=true ->lreach valid_authority_body m q s ->evaluate(q,s)=(o,t) ->
launch_flow o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut ((((Layout & Tables & Pair & Words) & _ & (Cold & Cache) & Fields) & Rows0) & J0);pose proof(lreach_reached _ _ _ _ Lex)as Visit.
pose proof(publisher_identified start s q (proj1 M)(reached_trans _ _ _ _ _ _ Global (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(registered_publisher_prefix s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp & mid & fin & H & Site & Dst & Pub & End & Live & Top & Size & Cells & Names).
pose proof(lreach_reached _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(authorization_tables_floor s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout (proj2 Tables) Ms H Top (aligned_heap_next _ _) ltac:(lia) _ D (reached_byte_order _ _ _ _ PubReached) _).
+ intros k [<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+ intros c Fit;apply Cells;now left.
- apply(authorization_tables_frame s mid written second hp _ Pair H Top (aligned_heap_next _ _) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite <- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables)) owned H Top ltac:(lia) (Names (strlit "bs") ltac:(discriminate)) (Names (strlit "ts") ltac:(discriminate))
D (reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a (or_introl Bound)) L0
(Names journal_key ltac:(discriminate)) Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0 & _ & _ & _ & H0 & _ & _ & _ & Tx & Fm & Mf & Lim & _).
pose proof(warm_heap_unique s h0 hp H0 H)as Eq0;subst h0.
refine(tx_rows_ready_low s mid tx hp _ Rows0 H Top ltac:(lia) D (reached_byte_order _ _ _ _ PubReached) ltac:(lia) _).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top (aligned_heap_next _ _) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Names (strlit "ws") ltac:(discriminate)) _
D (reached_byte_order _ _ _ _ PubReached) _ Cold Cache).
+ intros k [->| ->];apply Names;discriminate.
+ intros a Low _;apply Cells;now left.
- refine(transfer_fields_message_write s mid bs tx msg fence first addresses hp _ 48 ev owns (proj1(proj1 Tables)) owned
H Top ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D (reached_byte_order _ _ _ _ PubReached)
(Names (strlit "ts") ltac:(discriminate)) _ _ Fields).
+ intros a Low _;apply Cells;now left.
+ unfold gas_cell;apply Cells;right.
destruct rec as(Low & High & _);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz & Cap);change(w2n(heap_next hp(n2w 24))<=scratchStart)in Cap.
rewrite frame_slot_offset by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach valid_authority_body m publish_code mid)by(exact(join_lexical_paths _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(mapped_lexical_check publish_code mid Joint (fun _=>false) outside_capture Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(join_lexical_paths _ _ _ _ _ _ At V)as Caller.
pose proof(lreach_reached _ _ _ _ Caller)as VC.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(reached_return_time _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(outside_capture_cases f Write)as(W & Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x (set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC) eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t (mapped_preserved _ _ _ _ Pub Mm) (f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Fin). }
exact(run_valid_body_writers m last r Joint lower Mbody E Flow Time Same Buffer Step (conj Init(fun J=>J))).
Qed.
End Accepted.
End Qz35f8.

Module Qz35f9.
Import Qzd52.
Import Qz35c0 Qz35ce Qz35c1 Qz35b0.
Import Qzdef.
Import Qz35d4 Qz3312.
Import Qz35c4 Qz35cb Qz35e2 Qz2d34.
Import Qz35e5 Qz1e6f.
Import Qz123e.
Import Qz35e7 Qz2d2b Qz2d1c.
Import Qz35c7 Qz165b.
Import Qz35c5 Qz35e9 Qz450.
Import Qz35eb Qz2d2f.
Import Qz35c8 Qz35ea Qz1218 Qz1659.
Import Qz2d0a Qz1d8f Qz35ee.
Import Qz35d3 Qz17c Qz6ad.
Import Qz35ef Qz1d2f.
Import Qz35cc Qz35f0 Qz6ac Qz1e15 Qzd65 Qz8b7.
Import Qzd2a.
Import Qz35ec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e0f Qz1e13 Qz1e14 Qz10d5 Qz8d7 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1d34 Qz870 Qzaa4 Qzaa5.
Import Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz1e1a Qz1e19 Qz1e1d Qz1d32 Qzd62.
Import Qzde.

Import Qz1e30 Qz1d1d Qz1d6f.
Import Qzcf7.
Import Qz1e57 Qz1d76 Qz1d77 Qzc08 Qz670 Qz1be0 Qz1e2d Qz1010 Qz1e2f Qz1e2e Qz1785 Qz171c.
Import Qz35f2 Qz35ca Qz35f3.
Import Qz35bd Qz35bf Qz1e2c Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qz477 Qz149 Qz54.
Import Qz1631 Qz44f.
Import Qz35be Qz1620 Qzf0d Qz31b Qz5d5 Qz1d2a Qz1e17.
Import Qz1e1b Qzaa3.
Import Qz1e20 Qze11 Qz1e18 Qz332b Qze50.
Import Qz1d30 Qz1e24.
Import Qz3316 Qz1e09.
Import Qz1e15 Qz3318 Qz873 Qz673.
Import Qz3319 Qz1d2f.
Import Qz331a Qzd65 Qz8b7 Qz8f2.
Import Qz3311.
Import Qz331b Qze44 Qz8af Qzd0e Qz450 Qz1dc1 Qz4a.
Import Qz150a.
Import Qz3317 Qzaa2 Qzaaf Qzdc0 Qz3e4 Qz173 Qz17c.
Import Qz31e.
Import Qz3310 Qz170e Qz16af Qz170b Qz618 Qz81 Qz479 Qz4e8 Qze01.
Import Qze17 Qz621.
Import Qz331c Qz165b.
Import Qz330e.
Import Qz3305.
Import Qz330d Qz1e6f.

Import Qz321 Qz31b3 Qz3322 Qz107e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz330b Qz3328 Qz3302 Qz3218.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3304 Qz3329 Qz473 Qz3dc Qz332a Qz670 Qzde.
Import Qz35f4 Qz15c5 Qz1d74 Qz673 Qz123d Qz2d0c Qz1d95 Qz16af.
Import Qz35f5 Qz35f7 Qz35f8 Qz1d8e Qz2d2a Qz101e Qz1010 Qz1d1d Qz1d6e Qz1715.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop (after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached Qz1e.entry_call start deleg_body call ->memory_globals call=memory_globals after ->
(exists depth,reached process_child_tail after depth_prepare depth /\memory_globals depth=memory_globals after /\reached depth_prepare depth deleg_body call) ->
active_child call frame ->ordinary_warm_target after msg tab ->gas_cell after frame 168=Word tab ->
~(exists env,gas_cell after msg 8=Word env /\gas_cell after env 152=Word(n2w 0)) ->
heap_ptr_at call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in head prefix_base written 20 24 second ->created_table head second upper 20 24 ->Data frame head ->written_frame call head written ->
reached deleg_body call authorizations_loop head ->evaluate(authorizations_loop,head)=(r,last) ->launch_flow r ->lower<=clock last ->
gas_cell call msg 8=Word te ->gas_cell call msg 0=Word ben ->gas_cell head te 144=Word auths ->gas_cell head te 152=Word count ->
has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->has_word head(strlit "msg")msg ->
has_word head(strlit "te")te ->has_word head(strlit "benv")ben ->has_word head(strlit "auths")auths ->
has_word head(strlit "n")count ->has_word head(strlit "i")(n2w 0) ->
Data frame last /\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,authorization_header_address frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k (after:S) frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(block_key_address bs)+52<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
mapped start ->reached Qz1e.entry_call start process_child_tail after ->
opened_child_layout after frame ->ordinary_recipient_cells after msg bs ->
bounded_warm_target after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns /\
index_message_separation after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
creation_journal_bounds bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached process_child_tail after p x ->creation_journal_names x log) ->
tx_rows_ready after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same (depth & ToDepth & EqDepth & ToCall) Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(wrapper_saved_word pl bo a \/auth_band start bs a) \/authorization_header_address frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite (proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite (Qze50.reached_byte_order _ _ _ _ Global),(Qze50.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(registered_scan_same_data after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same) Dom Byte Own Scan)as(CallScan & CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr & Low & High & _);unfold sourceBase in Low;lia).
destruct(authorization_catalog_at_loop_head call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg (proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory & _ & Lookup & IndexCover).
pose proof(authorization_layout_initial written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(authorization_tables_initial head written second upper Base Order St New)(proj1 New) Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp & os & fs & ws0 & Ptr & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Blk & Tx & Warm & Gr & ND & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as <-.
destruct FreeHead as(w & (Field & Head) & BeforeTab & MsgB & TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as <-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n heap_limit<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA & _)];[|left;lia].
exact(authorization_words_outside frame msg tab hp pl bo a Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower process_child_tail after msg packet process_child_tail after D Origin (reached_root _ _))as(bs0 & Bs0 & Key0).
rewrite Bs in Bs0;injection Bs0 as <-;exact Key0. }
assert(Link:gas_cell head msg 152=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:gas_cell head tab 72=Word(n2w 0)).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept by(left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:gas_cell head frame 168=Word tab).
{ destruct Fg as(_ & _ & _ & _ & Kept).
unfold gas_cell;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo & Hi & _);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x /\tx_rows_ready x tx).
set(Extra:=fun (key p:word 64)(len:N)=>p=key /\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) x /\tx_rows_ready x tx).
set(P:=fun x=>P0 x /\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x /\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first (with_authority owns key) L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own) Eq Dm Bm Fee Store0). }
split;[|exact(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) (or_introl Own) Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach authorizations_loop head capture_authority sc ->
Qz81.entry_call sc(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z) in
(exists q,lreach capture_authority sc q u) ->Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->finish_or_error o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key /\
Ext key t' /\owned_query 20(with_authority owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u (q & Path) En Run Fin live (Old & J0).
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(lreach_reached _ _ _ _ Path))as Ru.
assert(Cur:active_child u frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite <-E in WarmStep.
destruct(WarmStep (reached_trans _ _ _ _ _ _ Global Rc) Enr Er Nz Rec Prefix ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0 & V0 & Live0 & RowsK & Query0 & J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm ((Old & Ry) & J0);split.
2:{ intros First;destruct(J0 First)as(A0 & B0 & L0 & Fee & Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old)))) Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(loop_rows_same x y tx Ry (f_equal fst Eq)(f_equal snd Eq) Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(loop_head_tx_rows after call head tx hp Rows0 Same Dom Byte ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) ltac:(lia) Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj (proj1 DataHead)(conj(authorization_tables_initial head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y ((Result & Ry) & J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:runtime_tables_owning y bs tx msg fence first owns).
{ exact(runtime_table_restriction y bs tx msg fence first (with_authority owns key) owns (fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns (Extra key) y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (with_authority owns key) hp second watch frame owns (Extra key) y owns Result Small)). }
assert(Sites:forall selected b entry (R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached deleg_body call b entry ->mapped entry ->
(forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected) b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns (Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia) ltac:(lia) PlBs BoTx KeyBo BeforeTab ltac:(lia) _).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_ & <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (proj1 Mcall)
(eq_refl:keeps_key sk_key after_init_name deleg_body=true) Inside));exact Key. }
assert(Child:active_child x frame).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,has_word x(strlit "addr")key /\runtime_tables_owning sub bs tx msg fence first Kx /\owned_query 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab (Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M (reached_trans _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
| reached _ _ (dispatch_set_call ?field) _ =>
destruct(Keys field x Visit0 ltac:(discriminate))as(key & Name & Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns (Extra selected) D)as StepW.
rewrite <-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW)) RunW FlowW TimeW (Inc _ _ Prefix)
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia) Prior)as(PostW & NextW).
split;[exact PostW|].
intros(BsK & KL & LT & F0 & St0).
refine(conj BsK(conj KL(conj LT (NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=with_authority owns selected in writer_nowarm f=true ->List.In f loop_readers ->
lreach authorizations_loop head q u ->calls_here q f xs ->Qz81.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u) in
evaluate(b,entry)=(o,y) ->finish_or_error o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,has_word entry(loop_key_name f)key /\owned_query 20 R key) ->
E0 selected entry ->E0 selected y /\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(dispatch_set_call field)x ->field<>transaction_code ->
exists key,has_word x(strlit "addr")key /\owned_query 20 R key).
{ intros field x Vis Ne.
rewrite(Qz1218.entry_body _ _ _ _ _ _ (proj1 Mu) Enter)in Vis.
destruct(authorization_mark_key entry x f field Write Read (proj1 Mu) Vis Ne)as(Nc & Keep).
destruct Addr as[Bad|(key & Nm & Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(reached_trans _ _ _ _ _ _ Global At) Rec (Inc _ _ Own) Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach authorizations_loop head capture_authority sc ->P sc ->
lreach capture_authority sc q u ->calls_here q(strlit "validate_authorization_checks")xs ->
Qz81.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->finish_or_error o ->lower<=clock y ->
exists key,has_word u(strlit "rec")key /\Ext key y /\owned_query 20(with_authority owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lq))as Mu.
destruct(validation_entry sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh (Some(panSem.Return v)) t Lex Enr Er Nz
(ex_intro _ recovery_warm Path0) En Run Logic.I Old))
as(key & Name & Arg & Live & Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q (strlit "validate_authorization_checks") xs u b ls rt o y key
ltac:(vm_compute;reflexivity) ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time (or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok & J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_ & _ & _ & Words) & DataLast) & _) & J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(run_reserved_selection head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(capture_leaf_calls head sc y o lower P (path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Lex)) Lex Run Fin Time SameP _ _ Old).
+ intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
* pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite <-E in StepR.
split.
1:exact(StepR (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Rec Prefix
ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite <-E in Ret.
exact(Ret (reached_trans _ _ _ _ _ _ Global Local) Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region) Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
* destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key & _ & Result & _).
exact(Drop key z Result).
+ intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key & _ & Res & _);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc check_after_warm check [auth_arg;Var Local(strlit "rec")] fn ll shape (Some(panSem.Return ok)) y
Lex Old Path (conj eq_refl eq_refl) En Eval Logic.I Time)as(key' & Name' & Result & Q).
unfold has_word in Name,Name';rewrite Name in Name';injection Name' as <-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=with_authority owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y /\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns (Extra key)
(Inc _ _ Own) Order Rec Outside m y o M (reached_trans _ _ _ _ _ _ Global Site) Lex Eval Flow Cut _ (proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site (lreach_reached _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ call _ _ (proj1 Mcall) delegation_keeps_active Local))as G.
assert(CurEv:active_child u frame)by(unfold active_child;rewrite G;exact Active).
destruct(fee_entry f)eqn:Fee.
+ destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns (Extra key)
Mu CurEv Rec ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (Inc _ _ Own) Fee Enter Run Prior)as(PostF & KeepF).
split;[exact PostF|].
intros(A0 & B0 & L0 & F0 & S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+ destruct(classic(f=strlit "get_code"))as[->|Ncode].
* exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity) Lq Here Enter Run Fin Time (or_introl eq_refl) Prior).
* destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(body_query_argument head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time (or_intror(ex_intro _ key(conj Arg Q))) Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(writer_nowarm_cases f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall (R0:word 64->N->Prop) p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=function_body guestFn_get_account \/p=function_body guestFn_modify_state_commit) ->
reached deleg_body call p x ->has_word x(strlit "addr")key ->owned_query 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns (Extra key) in
live x ->tx_rows_ready x tx ->(live y0 /\tx_rows_ready y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns (Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(reached_trans _ _ _ _ _ _ Global VisX) Rec (Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(getter_mark_key _ x x0 field key (or_intror(or_introl eq_refl)) (proj1 Mx) Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab (Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa (reached_trans _ _ _ _ _ _ Global VisX) ClockX
(JournalAt _ x (reached_trans _ _ _ _ _ _ ToDepth (reached_trans _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0 (fun a len O=>Inc0 _ _ (Sub a len O)) Room Rec Geo PlBs BeforeTab ltac:(lia) ltac:(lia) Link EvalX Px)as(FinalX & KeepX & TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz450.declaration_base _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns (Extra key) tab key q xs b ls rt out
M Base0 Global (reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ Lex)) Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _ (Sub a len O)) Geo ltac:(lia) Order Sp PlBs BeforeTab ltac:(lia) Link
(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX))) RunStep (proj1 Prior)(proj2 Prior)). }
pose proof(valid_body_mutation_addr m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qz1218.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=function_body guestFn_increment_nonce)in Id;subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(quiet_call_finishes_as_return u z (strlit "increment_nonce") xs _ ls rt out (proj1 Mu) ltac:(vm_compute;reflexivity) Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns (Extra key) entry z v Mu Order Outside Rec (Inc _ _ Own) Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(reached_return_time _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv (fun _ _ H0=>H0) _ VisX (Bind key Addr) Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold heap_ptr_at;rewrite(f_equal snd Same:globals call=globals after);exact Ptr) Fg
ltac:(lia) Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:has_word u(strlit "authority")key).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qz450.declaration_base _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0 & _ & _ & _).
pose proof New as(_ & _ & (_ & Hi) & _).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0 (reached_trans _ _ _ _ _ _ Global Site) Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia) Outside Rec Prior Below)as(PostT & _ & KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame /\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & _ & Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New (DataH & Rest) Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End & J & _).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Qz35f9.

Module Qz35fa.
Import Qz22e9 Qz32fb.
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
Import Qz662 Qzd4 Qz8b1 Qz2e5 Qz673 Qz2fab Qz2faa Qz2fac Qz2e2c Qz60b Qz5 Qz670 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz32fc.
Lemma ordinary_target_seed {F}(s:state 64 F) bs msg (owns:word 64->N->Prop):
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\gas_cell s msg 32=Word ptr) \/
(exists key,gas_cell s msg 32=Word key /\aligned 3 key=true /\w2n msg+176<=w2n key /\owned_query 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns (n2w 88:word 64)(w2n bs+80-88) ->
receipt_root_query s msg owns /\
(root_structure (initial_frames s) ->target_stack s bs msg (initial_frames s)) /\
balance_target_owned owns s.
Proof.
intros Ptr [(key & Low & High & Name)|(key & Name & A & Beyond & Query)] Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intro Root;exact(target_stack_seed (initial_frames s) bs msg Root Ptr (ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:owned_query 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a (j & J & ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold contained_word;rewrite(query_cell_address key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as <-;exact Query|].
split.
- intros(e & r & E & R & Tag) ev rec tail (X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(chain_determined _ e r _ Ch _(spill_root (initial_frames s) e r Tag))as Eq.
injection Eq as ->.
apply target_frames_cons;split.
+ left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+ intros [|i pre] p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Qz332b.
Import Qzd62 Qzd65.
Import Qz332c Qz3290 Qz2f01.
Import Qz31ef.
Import Qz31ee.
Import Qz31e5.
Import Qz31f2.
Import Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz1f3e Qz208f Qz2090 Qz1f4d Qz8b7 Qzf0c Qz46c Qz46d Qz1 Qz1e6f Qz464 Qz44f Qz1a9 Qz1b3 Qz1b4 Qz8b1 Qz15aa Qzf Qz18 Qz1da Qz2e5 Qz5d5 Qz15af Qz1fe6 Qz1ecd Qz18b3 Qz81 Qz55 Qz2fba Qz305f Qz305d Qz2f9d Qz234e Qz3059 Qz3061 Qz234d Qz2467 Qz2f9a Qz303c Qz30e4 Qz30ea Qz30e9 Qz2faa Qz2fac Qz2e2c Qz15bf Qz1dc1 Qz60b Qzf0d Qz5 Qzd2a Qz1e Qz3b9 Qz8f2 Qz22e7.
Import Qz3193 Qz2f7a Qz316a.
Import Qz206a Qz31b2.
Import Qz31b3 Qz306b Qz3060.
Import Qz31f3 Qz31d9 Qz31f0 Qz4f Qz23 Qz2097 Qz2092 Qz20f8 Qzf46 Qz2ac.
Import Qz3 Qze97 Qz3264 Qz3265 Qz3266 Qz3268 Qz3269 Qz326b Qz3270 Qz328d Qzd52.
Import Qz328e Qz328f Qz189a.
Import Qz234c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz3405 Qz33a8 Qz3305 Qz3290.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3406 Qz33a5 Qz33a1 Qz33a2 Qz304c Qz1631.
Import Qz33af Qz3075 Qz1765 Qz114a Qzc08 Qz3302 Qz2c04 Qz33ac Qz3403 Qz175d Qz1759 Qz3076.
Import Qz348b Qz31de Qz3223 Qz2c1c Qz33f8.
Section Driver.
Variables (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qz3305.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qz3305.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs (start s:S) :=
history_read_limit s dir (w2n tx) /\message_warm_order s msg /\
caller_table_links (initial_frames s) /\cache_read_layout s dir /\
(forall ev,active_child s ev ->gas_cell s ev 112=Word msg /\child_message_links s ev msg /\cell_nat s ev 16=0) /\
driver_target s bs tx msg fence first /\
protected_driver start bs pl rows n bo arr tx log buf msg fence first (initial_frames s) /\
ordinary_range_roots start (lower+1) /\ordinary_range_debits start (lower+1).

Theorem reserved_active_heads input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) /\
GW start wide s /\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit & Warm & Links & Cache & Fields & Dest & Entry & Roots & Due).
destruct(history_reservation_seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live) Limit Warm (proj2(proj2(proj2(proj2 Bounds)))))as(hp & parts & records & zones & index & Hptr & Max & Frozen & Group & Span).
set(base:=fun b len=>owns b len \/ (directory_read_piece s hp dir parts records zones b len \/instance_segments index b len)).
destruct(reserve_driver_target s bs tx msg fence first base Group Dest)as(wide & Wide & Incl & TargetSeed).
assert(Cover:covered_reads dir (w2n arr+128) (w2n tx) wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len (or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h & _ & _ & _ & _ & _ & Hi & BT & _ & _ & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bds).
change(w2n heap_limit)with scratchStart in Hi.
assert(Area:wide (n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide (fun e E=>proj1(Fields e E)) TargetSeed ltac:(lia) Area)
as(QueryW & Initial & Target).
assert(Stack:driver_stack_placed (initial_frames s)).
{ destruct(proj1(proj1 Entry))as(ev & rec & tail & root & stack & (Start & _ & e & r & Act & C & Fr & Lo & Hi0 & _) & _).
pose proof Start as(A' & C' & _).
unfold active_child in Act,A';rewrite Act in A';injection A' as <-.
rewrite C in C';injection C' as <-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=selected_cache_reads s (w2n tx) wide).
pose proof(select_cache_reads s dir (w2n arr+128) (w2n tx) wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p /\24<=len /\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len (proj1 Z))as(Lp & Sz & _).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj (fun b len Own=>Incl b len (or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL & LB & BA & AT & AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:unpaired_releases_from Qz1e.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:saved_pair_words Qz1e.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(ordinary_live_entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp (fun high Le0=>Seeds high ltac:(lia)) (proj1 M) At Digit Sponge Low ltac:(lia) ltac:(lia)
(fun b len R=>Base b len(or_introl R)) Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E))) Map
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room Target Entry (Fuel _) Nib Out Base
(conj(conj(proj1 W)(caller_table_links_frame (initial_frames s) s eq_refl Links))
(registered_stack_frame (initial_frames s) s eq_refl Stack)) Selected
(selected_cache_clear s (w2n tx) wide) (fun b len R=>proj1 R) Sizes
x (history_linked _ _ _ H) O ltac:(unfold cut;lia) _).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k (s t:S) rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start driver s ->under_output start driver s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->digit_workspace_before start pl ->w2n(block_key_address bs)+64<=w2n arr+128 ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
creation_journal_bounds bs tx log bo arr floor ->
(forall x,reached driver s frame_loop x ->creation_journal_names x log) ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~settled_root_entry s ->~matched_empty_root s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~settled_root_entry s /\~matched_empty_root s))as[(A & B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _ (Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut (Init A B))
as(wide & _ & Base & W & Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _ (or_intror(conj eq_refl eq_refl))) Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.
End Qz35fa.

Module Qz35fb.
Import Qz2e04.
Import Qzd2a Qz1ae7 Qz165b.
Import Qz2e02 Qzdbd.
Import Qzf0d Qz673.
Import Qz2e0f Qz2e1a Qz2e11 Qz54 Qz1e6f Qz1e6b Qzd52 Qz2e0b Qz2e0e Qz2e0a.
Import Qz2e1b Qz1e68 Qz1e63 Qz1e5e Qz2022 Qz55.
Import panLang.
Import Qz2e1c Qz2e3c.
Import Qz2e03 Qz4a Qzd4.
Import string.
Import mlstring.
Import Qz1.
Import Qz1e5d Qz2e0d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz1e60 Qz17e9 Qz23 Qz1659.
Import Qz1fe2 Qz2e01 Qz2e3d.
Import Qz2e3e.
(* Isolate the deployment half of creation_updates_sound. The cache proof
   consumes this seed before any process_create_message updates. *)
Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
forall en mid val packet stop,let owns:=add_interval base packet stop in
creation_deploy_operand en bs tx msg fence first owns ->creation_cold_rows en tx fence ->
creation_journal_names en log ->empty_creation en msg fence ->gas_cell en msg 24=Word(n2w 0) ->
creation_placement en msg ->message_sender_region en bs tx msg fence first ->
wrapper_packet_origin start lower (function_body guestFn_account_deployable) en msg packet ->
reached Qz1e.entry_call start (function_body guestFn_account_deployable) en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
creation_journal_seed mid bs tx log msg fence first owns /\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns (KeyRegion & Target) InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qz35fb.

Module Qz35fc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f38 Qz273e Qz2697 Qz1767 Qz4a Qz177b Qz11c8 Qz54 Qzed2 Qz1395 Qz5 Qz670 Qzc08 Qz11bd Qz1778 Qz159 Qz10e4 Qzc0d.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qz1c09 Qz1f0a Qz1c13 Qz3220 Qze97 Qzf0d.

Import Qz20d6 Qz17c Qz2b5 Qz1 Qz381 ProtectedGlobal Qz1399 Qz18 Qzd4 Qz1321 Qz44f.
Import pan_commonProps.


Import Qz32fd Qz139d Qz139e.
Import list.


Import Qz32fe Qz3301 Qze99 Qz81 Qz54 Qz2ac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3302 Qz3218 Qz3240 Qz3242 Qzd65 Qz8b7 Qzd66 Qzd62 Qzddd Qz22f1 Qzd52.


Import Qz1c51.
Import Qz330b Qz31e Qz55 Qz4f.
Section Cache.
Variables (start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap (s:S):P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & H & A & L & _).
exists h;auto.
Qed.

Lemma exit_transfer (s t:S) hp: mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W (w & q & owns & bytes & Region & MsgGap & Owned & End & Work & Placed & L & Gap & Apart & Tables).
pose proof Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia) W L Placed)as(NewQ & PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(owning_heap_frame s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move (s t:S):mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h & H & A & L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold heap_ptr_at;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev (s:S) val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h & H & A & L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold heap_ptr_at;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.
End Qz35fc.

Module Qz35fd.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.

Import HostMemory.
Import Qz35fc Qz3302 Qz8b1 Qz2025 Qz2024 Qz17c Qz1ef9 Qz1386 Qz1e84 Qz4a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(function_body guestFn_create_finish).
Local Opaque evaluate guest_table guestAst.
Section Deposit.
Variables (start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

(* During fee charging the table frames expose only the block and
   transaction pointers. Remember the state with the original witness
   pointer and recover that pointer at the two control-flow boundaries. *)
















End Deposit.
End Qz35fd.

Module Qz35fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz13cc Qz8b1 Qzde Qz4a Qz1d34 Qz15bf Qzf0d Qzddd Qz159 Qz81 Qze1 Qz2ac Qze3 Qz18 Qz1e Qz3 Qz5 Qz2ef Qz48f Qz123e Qz173 Qz473 Qz3c9 Qz2b5 Qz17c ProtectedGlobal Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import HostMemory.
Import Qz2020 Qz3218 Qz3302 Qz330b.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma cleanup_keeps_workspace {F}(s t:state 64 F) f args p ls rt r:
mapped s ->creation_cleanup f ->Qz81.entry_call s f args p ls rt ->
let en:=set_locals ls(dec_clock s)in evaluate(p,en)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Names Enter en Run.
refine(full_globals_sound _ _ (preserves_key_sound _ 4) p _ en t _ (proj1 M) Run).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct Names as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "refill_frame_state_gas") vs [] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s (strlit "frame_halt") vs [(strlit "err",One)] _ One p ls rt (proj1 M) Fn ltac:(rewrite(proj1 M);exact Look))as ->.
vm_compute;reflexivity.
Qed.
End Qz35fe.

Module Qz35ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz2020 Qz3b5 Qz81 Qze1 Qz3 Qz5 Qz150a Qz2b5 Qz36e Qzdc2 Qz8b1 Qz8c Qz50 Qz18 Qz1e Qze3 Qz2ac Qzddd Qz159 Qzde Qz4f Qz13cc Qz477 Qz473 Qz4a Qz3de Qz1262 Qz36d ProtectedGlobal Qz1.
Open Scope N_scope.

Import Qz1c6c Qz479 Qz16f2 Qz60c Qz55 Qz54 Qz31e Qz478.
Import Qz2022 Qz35fe.
Import Qz2021.
Section Catch.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(child message:word 64).
Let live(s:state 64 F):=P s /\active_child s child.
Hypotheses (M:mapped start)(Fr:frame_record child)(Empty:global_word start(strlit "evm_empty")).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Hypothesis calls:forall q f args,(f=strlit "create_finish" \/f=strlit "state_restore") ->
calls_here q f args ->forall s p ls rt r z,reached root start q s ->P s ->active_child s child ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
finish_or_error r ->P z.

Lemma workspace_deposit_invocation q f args:List.In f deposit_calls ->calls_here q f args ->
forall s p ls rt r z,reached root start q s ->live s ->
(f=strlit "create_finish" ->args=[Var Local(strlit "msg");Var Local(strlit "child")] /\has_word s(strlit "msg")message) ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->live z.
Proof.
intros Member Here s p ls rt r z At (Ps & Act) Named Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[|exact(active_after_deposit_call s z f args p ls rt child r (proj1 Ms)Member Enter Act Run)].
destruct(decide(f=strlit "create_finish" \/f=strlit "state_restore"))as[Exp|Other].
- exact(calls q f args Exp Here s p ls rt r z At Ps Act Named Enter Run Flow).
- assert(Helper:creation_cleanup f).
{ unfold creation_cleanup;cbn in Member;intuition congruence. }
destruct(heap s Ps)as(h & Hp & Al & Max).
destruct(creation_cleanup_frame s z f args p ls rt child r Ms Helper Enter Fr Act Run Flow h Hp Max Al)as(H & A & I).
exact(transfer (set_locals ls(dec_clock s)) z h Ms H (cleanup_keeps_workspace s z f args p ls rt r Ms Helper Enter Run) (same s (set_locals ls(dec_clock s)) eq_refl Ps)).
Qed.
Lemma workspace_deposit_plain f args:f<>strlit "create_finish" ->List.In f deposit_calls ->preserves_phrase root start live(discard_call f args).
Proof.
intros NotFinish Member;refine(mapped_invariant_check root start live (fun _=>false)(fun g=>bool_decide(g=f)) _ M _ _ _ _).
- intros s t Ms E D B (Ps & A);split;[exact(move s t Ms E D B Ps)|unfold active_child;now rewrite(f_equal snd E:globals t=globals s)].
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;intros s p ls rt r z At Live Enter E Flow;exact(workspace_deposit_invocation q f es Member Here s p ls rt r z At Live ltac:(contradiction) Enter E Flow).
- cbn [discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Lemma workspace_deposit_store q:(q=empty_result_store \/q=zero_result_store) ->preserves_phrase root start live q.
Proof.
intros Kind s r t At (Ps & Ev) E Flow;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(heap s Ps)as(h & H & A & Max).
destruct(placed_result_store s t q child h r Ms Ev Fr (reached_global_word _ _ _ _ _ At Empty)H A Max Kind E Flow)as(Fm & G).
split;[apply(transfer s t h Ms Fm);[now rewrite G|exact Ps]|unfold active_child;now rewrite G].
Qed.
Theorem workspace_placed_deposit_catch:forall s r t,reached root start deposit_catch_call s ->live s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->live t.
Proof.
assert(SameLive:forall s t,state_frame t=state_frame s ->live s ->live t).
{ intros s t E (Ps & A);split;[exact(same s t E Ps)|].
change(active_child(state_frame t)child);rewrite E;exact A. }
unfold deposit_catch_call;apply(scoped_handled_call root start live SameLive (fun s=>has_word s(strlit "msg")message)).
- reflexivity.
- intros s p ls rt r z At Live Named Enter E Flow.
refine(workspace_deposit_invocation deposit_catch_call (strlit "create_finish") [Var Local(strlit "msg");Var Local(strlit "child")] (or_introl eq_refl) (conj eq_refl eq_refl) s p ls rt r z At Live _ Enter E Flow);intro;auto.
- rewrite deposit_handler_shape;repeat apply preserves_seq.
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_plain;[discriminate|cbn;tauto].
+ apply workspace_deposit_store;now left.
+ apply workspace_deposit_store;now right.
Qed.
End Catch.
End Qz35ff.
