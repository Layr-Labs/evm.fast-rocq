From Candidate Require Import ProofBatch0000 ProofBatch0009 ProofBatch0004 ProofBatch0013 ProofBatch0014 ProofBatch0030 ProofBatch0043 ProofBatch0067 ProofBatch0071 ProofBatch0060 ProofBatch0133 ProofBatch0055 ProofBatch0047 ProofBatch0078 ProofBatch0057 ProofBatch0093 ProofBatch0063 ProofBatch0054 ProofBatch0051 ProofBatch0069 ProofBatch0068 ProofBatch0079 ProofBatch0077 ProofBatch0130 ProofBatch0114 ProofBatch0129 ProofBatch0084 ProofBatch0124 ProofBatch0005 ProofBatch0104 ProofBatch0126 ProofBatch0112 ProofBatch0125 ProofBatch0111 ProofBatch0076 ProofBatch0103 ProofBatch0022 ProofBatch0073 ProofBatch0035 ProofBatch0062 ProofBatch0042 ProofBatch0065 ProofBatch0120 ProofBatch0070 ProofBatch0075 ProofBatch0018 ProofBatch0015 ProofBatch0001 ProofBatch0074 ProofBatch0016 ProofBatch0023 ProofBatch0052 ProofBatch0053 ProofBatch0061 ProofBatch0046 ProofBatch0037 ProofBatch0026 ProofBatch0024 ProofBatch0006 ProofBatch0012 ProofBatch0038 ProofBatch0034 ProofBatch0028 ProofBatch0044 ProofBatch0089 ProofBatch0080 ProofBatch0105 ProofBatch0072 ProofBatch0132 ProofBatch0003 ProofBatch0123 ProofBatch0118 ProofBatch0045 ProofBatch0128 ProofBatch0087 ProofBatch0090 ProofBatch0066 ProofBatch0021 ProofBatch0059 ProofBatch0036 ProofBatch0091 ProofBatch0119 ProofBatch0056 ProofBatch0029 ProofBatch0027 ProofBatch0083 ProofBatch0082 ProofBatch0081 ProofBatch0011 ProofBatch0020 ProofBatch0019 ProofBatch0064 ProofBatch0094 ProofBatch0098 ProofBatch0095 ProofBatch0099 ProofBatch0086 ProofBatch0088 ProofBatch0127 ProofBatch0085 ProofBatch0039 ProofBatch0116 ProofBatch0007 ProofBatch0058 ProofBatch0092 ProofBatch0107 ProofBatch0102 ProofBatch0100 ProofBatch0101 ProofBatch0108 ProofBatch0097 ProofBatch0041 ProofBatch0106 ProofBatch0131.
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
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QazI.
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
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaG Qam Qei Qbw Qb9 QcF QLP Qzj.
Import QOR QO4 QPd.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QO5 Qfq Qo4 QIk QlV.


Import Qauc Qhw Qd4 Qar.

 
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
End QazI.

Module QD7.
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
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaG Qam Qei Qbw Qb9 QcF QLP Qzj.
Import QOR QO4 QPd.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QO5 Qfq Qo4 QIk QlV.


Import Qauc Qhw Qd4 Qar.


Import QazI Qye QaQ Qpm Qdh QaH Qa2 QaX Qam QOR.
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

Import Qri Qv4 Qva Qnt.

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
pose proof(Qva.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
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
End QD7.

Module Q29.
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
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaG Qam Qei Qbw Qb9 QcF QLP Qzj.
Import QOR QO4 QPd.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QO5 Qfq Qo4 QIk QlV.


Import Qauc Qhw Qd4 Qar.


Import QazI Qse Qng Qcw Qds.

 
Definition registry_reservations (old X:word 64->N->Prop) (hp top packet:word 64):=
forall b n,X b n ->
88<=w2n b /\24<=n /\w2n b+n<=w2n top /\segment_apart b n packet 96 /\
(w2n hp<=w2n b \/exists c k,old c k /\w2n c<=w2n b /\w2n b+n<=w2n c+k).

Import QD7.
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
End Q29.

Module QaxU.
Import Qam QlV QpS.
Import Qre.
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
Import QFK QlR Qub Qcx QnH Qri Qil Qde QlN QHo Qv4 Qnt QvF Qar Qad QJ Qac.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qauc Q29 Qva QD7.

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
End QaxU.

Module QaKQ.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU QD7 Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

 
End QaKQ.

Module Q2j.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Local Example history_keeps_directory:
keeps_key(strlit "bal_accounts")after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.
End Q2j.

Module QaEz.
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
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaG Qam Qei Qbw Qb9 QcF QLP Qzj.
Import QOR QO4 QPd.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QO5 Qfq Qo4 QIk QlV.


Import Qauc Qhw Qd4 Qar.


Import QazI Qye QaQ Qpm Qdh QaH Qa2 QaX.
Import ListNotations.

Import Qacm QD7 Qnt.
Import Q2i Qcpb.
Import QGi.
Import SourceSemantics.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qaf QG Qab Qaa Qai Qao QGW Qb3 Qac QRd QhZ Qs9.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QsV.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QdC Qa0 Qkm QcA Qbu QaO Qau Qbx QdX.
Import QFj QaY Qbg Qav Qak.
Import QMU Qg7.
Import QvQ QbB QbZ.
Import QdL Qag Qce QLq QeX Qdj.
Import Qok QbV QbL QbI Qa3 QaD QaJ.
Import QauU Q1v QOl.
Import Qbl.
Import extra.
Import QaB Qat QaM QbP QaC QfS QeY QcD Qba QaI.
Import Qbs Qch Qjd Qf3 QbJ.
Import Qga QfH.
Import QjF Qj7 Qj8 QhE Qe9 QcU Qcg QcV.
Import QjG Qg9 Qie.
Import QcH Qft QhO QaP.
Import Qg5 QeQ.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.

Import QaZ.
Import Qln Qq5 QQG.
Import Qqv.
Import QQ0 QaSs QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc Qbj.
Import QqE Qgo QHG QKa.
Import QaMI Qaeu QoW QbYh.
Import QIp QaoJ QbEv QqS QarL.
Import QbYi QbwZ QyD Qtd Qhz Qjm.
Import Qavh Qup QpS Qu7 Qaa2.
Import QbSM QbqL Qh1.
Import QdI Qcpc Qakt Qaw Qbn Qas Qfe.
Import Qgn.
Import Qim.
Import Qu6.
End QaEz.

Module Q9d.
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
Import QN QT QU QY QZ Qae QQ Qad QJ.
Import QaG Qam Qei Qbw Qb9 QcF QLP Qzj.
Import QOR QO4 QPd.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import QO5 Qfq Qo4 QIk QlV.


Import Qauc Qhw Qd4 Qar.


Import QazI Qye QaQ Qpm Qdh QaH Qa2 QaX Qam QOR.
Import lemmas.
Import ListNotations.

Import QD7 Qo9 Qac Qh1 Qv4 Qnt Qri.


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
End Q9d.

Module QK1.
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

Import Qcx Qa3 QqE Qa2 QTw Qr9 QHP Qgk QN Qar QaX.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import Qov QfO Qam Qh1 Qaz.

 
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
End QK1.

Module Qam1.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QPt QHP Qgk QqE Qok Qaz QfO Qbj Qam Qar QY QZ Qh1.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QK1 QD7 QlV Qnt QHo QlN Ql2 Qr9 Qcx QaX QaG Qae Qa3.
End Qam1.

Module QdAP.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QPt QHP Qgk QqE Qok Qaz QfO Qbj Qam Qar QY QZ Qh1.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QK1 QD7 QlV Qnt QHo QlN Ql2 Qr9 Qcx QaX QaG Qae Qa3.

Import Qov QWM.
Import finite_map.

 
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
End QdAP.

Module QalS.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QPt QHP Qgk QqE Qok Qaz QfO Qbj Qam Qar QY QZ Qh1.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QK1 QD7 QlV Qnt QHo QlN Ql2 Qr9 Qcx QaX QaG Qae Qa3.

Import Qov QWM.
Import finite_map.

Import QdAP QTU QbL QbV QO5 Qby Qtp.
Import panProps.

 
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
End QalS.

Module Qc09.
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
Import Qaw Qbj Qcx QBL Qby Qd0 Qas Qup QY QT Qah Qcg Qbn QZ Qaa2 QQ Qacm Qaf QJ QTU QWM Qu7 Qhz QN Qam Qar QG Qavh Qaz QpS Qtd QqS Qpm Qok Q7k Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QalS Qov QajQ QqE Qh1 QlV Qcx Qth QvG QO5 Qad.

Theorem merge_storage_reentry (initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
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
End Qc09.

Module QT6.
Import QWM QBL.
Import QUA.
Import Qac.
Import QvG.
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
Import Qaw Qbj Qcx QBL Qby Qd0 Qas Qup QY QT Qah Qcg Qbn QZ Qaa2 QQ Qacm Qaf QJ QTU QWM Qu7 Qhz QN Qam Qar QG Qavh Qaz QpS Qtd QqS Qpm Qok Q7k Qgo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QXz Qauu Ql2 QlV Qnt Qtp Qth Qad.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QTb Qad8 QqE QaX QWM.

Import QTn QD7 QaEz Q9d Qaw Qae Qse Qagq Qsg Qh1.

 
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

Import QK1 Qam1 QajQ QaH.
Import Qcw Qye.
Import Qacm Q2i Qakt Qde Qab QQ QZ Qaa QY.

Import Qc09 Qyq QMw Qov.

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
End QT6.

Module Qajz.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

 
Definition registry_clear_area (registry:word 64->table_instance->Prop)
(regions:word 64->N->Prop) (b:word 64) n:=
forall c k,regions c k \/ (exists ad r,registry ad r /\instance_segments r c k) ->
segment_apart b n c k.
Definition clear_records registry regions:=fun ad=>registry_clear_area registry regions ad 40.
Definition clear_zones registry regions:list_zones:=fun _ _=>registry_clear_area registry regions.




 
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
End Qajz.

Module QcqG.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qil Qde Qcw Qar Qam QaX Qby QbL QbV.

Import QkV Qtj Qfq QY QZ Qae.
Import QrE.
Open Scope N_scope.


 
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
End QcqG.

Module Qa3p.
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
Import Qcw Qby Qt3 QhT Qds QjV Qde Qil QgZ QQ Qam Qar Qad QaX.
Open Scope N_scope.

Import QlN Qri Qv4 Qnt QD7 Qii Qh1.

 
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
End Qa3p.

Module Qc1a.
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
Import Qcw Qby Qt3 QhT Qds QjV Qde Qil QgZ QQ Qam Qar Qad QaX.
Open Scope N_scope.

 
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
change(QY.gas_cell s tab 64=Word(n2w 1))in One;rewrite (proj2 Next) in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(QY.gas_cell s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as <-.
pose proof(proj2 X)as P;change(QY.gas_cell s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as <-.
exact(Entries i v Range Tag Val s (fun _ _ _ _ _=>eq_refl)).
Qed.


Import Qj1 Qlg QrE QYA Qum Qri QZ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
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
End Qc1a.

Module Qc1b.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.
Import Qbn.
Import Qye.
Import QgZ.


Import Qhz QcqG QrE Qt3 Qa3p Qng Qdq QdK Qds Qyq QkV Qcw Qby.

 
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
End Qc1b.

Module Qbjt.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.
Import Qbn.
Import Qye.
Import QgZ.


Import Qhz QcqG QrE Qt3 Qa3p Qng Qdq QdK Qds Qyq QkV Qcw Qby.


Import Qc1a Qc1b Qj1 Qlg QYA Qum Q29 QR6.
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
End Qbjt.

Module QaMT.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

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
End QaMT.

Module QaeO.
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
Import Qcw Qby Qt3 QhT Qds QjV Qde Qil QgZ QQ Qam Qar Qad QaX.
Open Scope N_scope.

Import QlN Qri Qv4 Qnt QD7 Qii Qh1.


Import QrE Qlg QlV QU8 Qse QkV Qtj.

 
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
End QaeO.

Module QaCG.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qri Qde Qcw Qt3 Qb9 Qe8 QcF Qe9 QcV Qg7 QaD Qad Qam Qo9 QZ QY QU Qei Qtj.

Open Scope N_scope.


Import Qil Qa3p QaeO QT6 Qajz QD7 Qj1 Qlg Q2i Qh1 QrE QU8 Qnt QlV Qse Qbj Qby QkV QaX Qar QN Qac QHP.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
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
End QaCG.

Module QaLG.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QaMT Qw5 QbL QbV Q2v.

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
End QaLG.

Module QbN7.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QaMT QaLG Q2v.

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
End QbN7.

Module QbN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qdu QdK QT QHG QU QQ Qyu Qx2 Qov Qgk QN QKa Qar Qaz Qh1 Qad Qgo QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QkL QaQ Qtd Qtp QUA Qhz Qby QxV QvG Qth Qad8 QbL QaLG QT6.

 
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
End QbN8.

Module QaHe.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qri Qde Qcw Qt3 Qb9 Qe8 QcF Qe9 QcV Qg7 QaD Qad Qam Qo9 QZ QY QU Qei Qtj.

Open Scope N_scope.


Import Qil Qa3p QaeO QT6 Qajz QD7 Qj1 Qlg Q2i Qh1 QrE QU8 Qnt QlV Qse Qbj Qby QkV QaX Qar QN Qac QHP.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaCG Qyq Qng Qds QbsL QxV.

Definition away_index ix (b:word 64) len :=
forall c k,instance_segments ix c k ->segment_apart b len c k.

 
End QaHe.

Module QbE1.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QbL QbV Qdw QgZ QrE QaHe Qah QxV Qw5.

 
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
End QbE1.

Module QaPp.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QaMT QaLG Q2v.

Import QbN7 QbN8 QaHe QbE1 Qdw QbL QbV.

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
End QaPp.

Module QaVP.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QaHe QbE1 QaLG Qad8 QWM QHx QUA Q2i QbL QbV.

 
End QaVP.

Module QdAQ.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QIl Qdh.
Import Qjm.
Import QOB Q9m Qri Qacw Qva QjV QPe.
Import Qei QcF Qt3 Qga QUz QcH QcT.
Import Qar QaHe QaX Qg7.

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
End QdAQ.

Module QdAR.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.
Import Qbn.
Import Qye.
Import QgZ.


Import Qhz QcqG QrE Qt3 Qa3p Qng Qdq QdK Qds Qyq QkV Qcw Qby.

Import QaHe QdAQ Qri.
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
End QdAR.

Module QbE2.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.
Import Qbn.
Import Qye.
Import QgZ.


Import Qhz QcqG QrE Qt3 Qa3p Qng Qdq QdK Qds Qyq QkV Qcw Qby.


Import Qc1a Qc1b Qj1 Qlg QYA Qum Q29 QR6.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaHe QdAR Qil Qri Qde.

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
End QbE2.

Module QaQi.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QK1 QTn Qov Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QaMT QaLG Q2v.

Import QbN7 QbN8 QaHe QbE1 Qdw QbL QbV.

Import QaPp QbE2 Qbjq Qub QDn QPM Qii QgZ QbiC QdI Qw5.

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
End QaQi.

Module QboD.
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

Import Qcx Qa3 QqE Qa2 QTw Qr9 QHP Qgk QN Qar QaX.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import Qov QfO Qam Qh1 Qaz.

Import QK1 QD7 QYL QaQ QaH.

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
End QboD.

Module QbE3.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import QboD QaH QaS Qc1 QkL Qye QbL QbV Qbd QU8 Qap1.

 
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
End QbE3.

Module QbJC.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import QboD QaH QaS Qc1 QkL Qye QbL QbV Qbd QU8 Qap1.


Import QbE3.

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
End QbJC.

Module QaKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaw Qas Qbn Qn4 QgZ Qdh QkC Quk QaZh QyN Qac Qub Qbjq QaQ Qar Qpm QEx Qad QapQ QBp.
Open Scope N_scope.

Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QboD QYL QK1 Qum Qc1 Qdw Qaz.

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
End QaKi.

Module QcfU.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QTn Qaz.

Import Qajz Qbjt Qj1 Qlg QYA Qum QkV.

Import QaMT QaLG Q2v.

Import QbN7 QbN8 QaHe Qdw QbL QbV.

Import QaPp QbE2 Qbjq Qub QDn QPM Qii QgZ QbiC Qw5.


Import QbE3 QbJC QboD QaQi QaKi QbTu QaKK QaCG Qauu Qov QK1 Q1N QbE1 QaX QdI Qc1 QxV QYL QUA QrE.
End QcfU.

Module QaVQ.
Import QXz QTb.
Import QaaE.
Import QFT.
Import Qii Quk.
Import Qxg.
Import QYR.
Import Qov Qaz.
Import Qbj QIp.
Import QHP Qgk QZ.
Import QPt.
Import Q0a.
Import Quu.
Import QZ9 QKa.
Import Qwv.
Import QaX.
Import QtZ Qh8.
Import QrA QBp QaQ.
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

Import Qaw Qcx Ql2 Qq9 QbG Qby Qd0 Qas Qup Qh8 QT QU Qnt Qbn Qn4 Qap QBq Qgn Qep QrB QvG Qth Qdh Qa6 QkC Qcc Qai QlV QJ Qc9 Qac QoX Qkf QpF QJn QIf Qub Qy8 QJe Qqz QFK Qum QtZ QvV QzX QnH QE0 Qhz QN Qam Qar QG Qaz QpS Qse Qtp Qtd QqS Qpm Qsg Qfe Qok QbZ QbB QxV Qad Qgo QdJ Qyq.
Import Q0b QVe QMk QM1 QTw Qik Qah Qaf Qaa Qak QQ Qa2 QY QqE Qh1 QaJ Qa3.
Import Q0n Qw7 Qew.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qaub Qauc QazI QaxU Q29 Qcw Qri Qhz Qse Qtp QpS Qng.

Import QD7 QaKQ.

Import QoF Qah Qd0 Qtw Q1w Qbs Qac.

Import Q2j QT6 QTn Qaz.

Import Qajz Qbjt Qj1 Qlg Qum QkV.

Import QaMT QaLG Q2v.

Import QbN7 QbN8 QaHe Qdw QbL QbV.

Import QaPp QbE2 Qbjq Qub QDn QPM Qii QgZ QbiC Qw5.


Import QbE3 QbJC QboD QaQi QaKi QbTu QaKK QaCG Qauu Qov QK1 Q1N QbE1 QaX QdI Qc1 QYL QUA QrE.


Import QnH Qhh QbX Qmf QoX QqE QfO QxV QHP Q1o QPt QYA.

 
End QaVQ.

Module QaWR.
Import QWh.
Import QVa.
Import QU0.
Import QUQ.
Import QCj.
Import QTn QTb.
Import Qaub.
Import Qii QjV.
Import Qaco.
Import Qxg.
Import QaVN Q1N Q9v Qj1 Qlg Qhz Quk.
Import Qgo QayB QaJ.
Import QaWQ.
Import QYA.
Import QbA QYL QaQ QmD QcT Qqa Qqt Qb1 Qc1.
Import Qov Qh1 Qar.
Import QaQ3.
Import QaPo.
Import Q9w.
Import Q9c.
Import Q8S Q8b Qab.
Import QajS Qgk Qum.
Import QY QtZ Qh8.
Import Qr9.
Import Qad8 QTU.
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
Import QbV QHG Q1h QaBG QZy Qaw Qcx Ql2 Qb0 Qby Qd0 Qas Qc5 QT QU Qd5 QbX QcR Qav Qbn Qap QZ QbF QaK Qak QaO QdN QrB QCB Qcb QQ QcP QaR Qa6 Qcc QdF QKD Qai Qer QfA Qaf QJ Qac Qoo Qew QaNJ QaU1 Q1o QFT QKN Qy8 Q2v Qr1 Qw7 Qhu Qqa Qrz Qqt Qdw Qco Qdx Qcn QeO QeB Qaa QN Qam Qar QG QbD Qaz Qaa8 QoF QPE Qfe QbZ Qals QbB Qad Qkm Qdp QpB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Import QQh.
Import Qajz QD7 QK1 QT6 Qqz QoX Qkf QvV Qc1.

Import QaCG QaPp QaVP Qad8 Qeq.

Import QaQi QaLG QaHe QaMT Qov Qtp Q2v Qj1 Qlg Qub Qad.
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

Import QcfU QaVQ QkC QgZ QD7 QaKi Qhg.
End QaWR.

Module Q8T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

 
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


Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.

Lemma results_cache_keys key:
(key=strlit "ws" \/ key=strlit "heap_ptr") ->
call_global_check key (preserves_key key 5) frame_results=true.
Proof. intros [-> | ->];vm_compute;reflexivity. Qed.

 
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
End Q8T.

Module QaAt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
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
End QaAt.

Module QVg.
Import Qax.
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
Import QrQ Qcx QmB QY QT Qah QU QbX Qap QrY QlE QpC QQ Qai Qaf QcB QJ Qs1 Qew QN Qar QG Qdi QiX Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import QqT QLq Qkc Qn0.

Import Qka Qa2 QaD Qar QaX Qam QY QaG QaL Qbu Qjr QaY QbZ Qaa QJ Qac Qa5 QbB QiT.
Import QQ Qab Qao Qae QcN.
Import QaA Qs9.

Import QTu QJ9.

Import QXn Qo0 QeC Qah ProtectedGlobal Qbo QsV QhZ QdB Qat.
Import extra.
Import QiT QG3 QUq Qag QQ Qan Qbl Qce QG QES Qt5 Qbt QbC QaCq.

Import QeR.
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
End QVg.

Module QanV.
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
Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import QaMw QVg Qew QqT QasR Qms Qdi Qb4 QbX QN.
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
 
Definition after_receipt_lookup (x:S):=
exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit /\
forall y top,heap_ptr_at y top ->w2n hp<=w2n top ->
memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Live y.















End Update.
End QanV.

Module QpM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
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
End QpM.

Module QFO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpM Qli Q4B QW2 Qaw Qas Qco Qbn Qbk Qkf QaE.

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


Import QJI.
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
End QFO.

Module QaZA.
Import QT.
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
Import Qaw Qas QY QU Qd5 Qbn Qhx QLR Qak QQ Qda QIa Qk0 QM8 Qbi Qs9 QJ8 QMF QKZ Qab Qai QJ QJK QEG QRI QK0 QFc QfO QgP Qco Qa5 QN QG Qaz Qad QhZ QzL QoJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QP3 Qhq Qah Qbb QfZ QfE QDv QaQ.

Import alignment.

Import HostMemory.
Import QQS Qew QvC Qzp Qli QNc Qap.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QG Qaf Qaa Qac QU Qbi QeC Qs9 Qay0 Qhq Qa5u Qaw QaQ Qco Qbn Qda Qh5 Qas QoF QpB QgZ Qr2 Qfe Qb4 Qbd Qe3 QbU QaG Qbk Qad QJ Qaz QaE QY Qka QhZ Qou QaR QbX.
Import QfO QZ Qbv QaY Qak Qa5.
Import QQ Qab Qao Qae QcN.
Import Qa4c Qhg.
Import Qam Qby.
Open Scope N_scope.


Import Qa6b QpM QanV QauR QaAr QAr QIc QFO.
Section Children.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child (entry:S) msg tx log buf dir floor fence first (regions:word 64->N->Prop):=forall en mid frame packet stop,
let owns:=add_interval regions packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) ->
(forall p z,reached process_body en p z ->creation_journal_names z log) ->
wrapper_packet_origin start lower process_body en msg packet ->reached QG.entry_call start process_body en ->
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
wrapper_packet_origin start lower route_site route msg packet ->reached QG.entry_call start route_site route ->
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
assert(Visit:reached QG.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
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
End QaZA.

Module QaQ6.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import Qaw QY Qd5 Qps QaGt Qcg QEe QpJ QaE Qrt QoG Qxp QaD Qa2 Qahd QaH Q5y Qar QaJ Qbe QaS QoJ.
Open Scope N_scope.


Import QGr QoW Qj4 Qb2 Qeh QcF QcV QwI Qre QaQ Qamg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qaw QVV QkF Qcx QhU Qim Qas QY Qd5 QaE Qkf QGr QDU Qco QaQ Qam Qar Qaz QoJ.
Open Scope N_scope.

Import Qli.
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
 
exists ws,(block_key_address bs),(fun _ _=>False);split.
- exact(runtime_subset s bs tx msg fence first _ _ Group (fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _ (conj Rows _))))).
+ refine(cache_owned_return s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold segment_apart in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End QaQ6.

Module Q7Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QazV QaCZ QazS Qawc QadY Qvg Qd2 QaK Qai Qaq QaW ProtectedGlobal Qah QeX QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import QpM QaGr QaNz.
Import Qas QT Qd5 QKR QB3 Qre Qa4 QQ Qab QeM Qan QJ QayP QaIf Q5B Qdw QN Qam Qad Qao QadY Qdp.
Open Scope N_scope.

Import alignment.

Import Qamg QaeW Qc1 Qahd QaP QmL QIe Q8T.

Local Example restore_ws:
call_global_check (strlit "ws")(preserves_key (strlit "ws") 9)(function_body guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

 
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
(QaIf.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior b len Live Floor Links Before))a C).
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
End Q7Z.

Module QcFX.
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
Import Qcx Qvb Qc1 Qas QY Qre QbF Qdl QaE Qb1 QbA Qahd QFz Qac Qag QSd Qkf QayF QJJ QZF Qhf Qi0 Qjm QaH Qam Qar Qad.
Import QmD.
Import Qyb.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Import QpP Q7Z QBp.

 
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
End QcFX.

Module Qa7o.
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
Import QJ Qaf Qac QT QN Qgg Qau Qao Qd2 QaEL QaA Qcu QU QQ QaI QaC QZ Qaa QaK QhJ QXk Qpb Qet Qdd.
Open Scope N_scope.
Import Parameters.
Import QG Qh0 Qawc Qvg QiL QaB QeN Qbi QgK Qaj1 QgT QaCZ QazS Qak Qai QbJ Qab Qwo Qay Qio QQ.
Import lemmas.
Local Opaque evaluate guest_table.
Import QadY Qmz QgU Qat QaU Qaj.
Import QcA Qan QdM.
Lemma epilogue_restore_at_entry {F}(s t:state 64 F)(P:state 64 F->Prop) lower:
code s=guest_table ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall q args x body ls rt v z,reached QgU.epilogue_call s q x ->
calls_here q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame s ->P call ->P z) ->
evaluate(QgU.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached QgU.epilogue_call s(function_body guestFn_frame_epilogue)en).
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

Import QpP QcFX QrA Qii Q7Z Qre Q5B Qdp Qit Qas.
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
End Qa7o.

Module Qazm.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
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

Import QhY Qc9.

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
End Qazm.

Module QNs.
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
Import QYQ QaAN QaxM QIc QaIQ Q8L QaJy Qas Qel QT Qah Qc8 QdM Qor QZ Qaq Qpr QaK Qak QaE Qa4 QQ Qab QeM QoT Qr4 Qex QUg Qaf Qan QJ Qbt Qag Qrl QUO QEF QS8 Qaa QN Qha QG Qrc.
Open Scope N_scope.
Import QFN QxE Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import QVW QbEX QaY QdM Qel.
Section Effects.
Variable Reg:S->Prop.
Definition cache_prologue_writer (p:S) lower f:=
forall site x args b ls rt v y,
reached prologue p site x ->calls_here site f args ->
QJ.entry_call x f args b ls rt ->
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
End QNs.

Module QnX.
Import QbZf Qayo Qik Qd0 Qby Qdw Qaw.
Import QQ3 Qgk.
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
Import QYQ QaLl QIc Q8L Q6l Qas QcC Qah Qc8 Qav QdM Qap Qaq QaK Qak Qcv QaE Qe6 QQ Qjv QKw Qex Qaf Qan QJ Qbt Qrl QEF Qaa QN Qha QG Qrc.
Import QQ3 Qgk.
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
Import QYQ QaAN QaxM QIc QaIQ Q8L QaJy Qas Qel QT Qah Qc8 QdM Qor QZ Qaq Qpr QaK Qak QaE Qa4 QQ Qab QeM QoT Qr4 Qex QUg Qaf Qan QJ Qbt Qag Qrl QUO QEF QS8 Qaa QN Qha QG Qrc.
Open Scope N_scope.
Import QFN QxE Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Qazm Qad QY Qae Qael Qnq QkF Qas Qby QNs QpM Qli Qc9 Qcx QgZ QaQ Qdw QaH.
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
reached QG.entry_call start prologue p ->active_child p child ->frame_record child ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
cache_prologue_writer Reg p lower (strlit "run_precompile").
Proof.
intros D start Reg Root Ev Fr BsLo ArrLo site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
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
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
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
End QnX.

Module Qaxt.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaBb QaY Qwo QbS Qav Q8n QRM QMT QgP Qdw QT QG QQ QJ Qaf Qab Qad QfO Qam Qas Qaw Qbn.
Open Scope N_scope.

Import SourceSemantics.
Import Q2q Qacz Qb7 Qai QdJ Qap QaQ Qfs Qcc Qe4 Qfk Qaa Qan QbC QU Qae QbN.
Import panProps.

Import QadI Qak Qhq.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxB Q2P QcT QoJ Qcz Qbk.
Import panLang.
Import Qjv QKg Q4K QHC QeR Qbt.
Import QafL QPY QLk Qar QaX.
Local Opaque evaluate guest_table guestAst.

Import Q0s Q1n QPY Q1H Qapn.
Local Abbreviation getter:=(function_body guestFn_get_account).

Theorem transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en key world:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
w2n world<=w2n arr+128 ->w2n world<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start world ->w2n sponge_frontier<=w2n world ->w2n world<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->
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
End Qaxt.

Module Qam2.
Import Qae QaG QaQ.
Import alignment.
Import Qaj Qb5 QaX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpM Qli Q4B QW2 Qaw Qas Qco Qbn Qbk Qkf QaE.


Import Qxu.
Import QaNz QmB Qcx QkF QZ QY.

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
End Qam2.

Module QbZp.
Import QrJ.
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
Import Qaw Qas QT QU Qd5 Q1n Qbn Qap Qak QQ Qab Qai QcT Qbd QJ QP7 QQR Qwm Qbri QPY Qb5N Qdw QgP Q0s Qapn Qaa QN QG Qwx QaG4 QVx QdJ Qdp.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Opaque evaluate guest_table guestAst.

Theorem payment_move_links input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall b len,base b len ->owns b len) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
caller_table_links en ->caller_table_links t.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Sender Recipient QS QR Names Geo InitialRows Init Run Cut Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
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
End QbZp.

Module QbJD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit QY QT QbHP QdM Qee Qff QZ QbM Qaq Qaj QaK QbS Qa4 QQ Qab Qbz Qex Qan QJ QaY Qac Qag Qwm QbiH Qdw Qhg Q2r Qaa QN QIV Qrc QaaN Qs2 Qad Qbk Qdp.
Import Qjt QyN QfD.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Transfers.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
 
Definition startup_frames (Inv:state 64 F->Prop):=
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Inv x ->Inv y) /\
(forall x y hp q r,mapped x ->table_heap_frame x y hp hp ->
(q=function_body guestFn_frame_exception \/globals y=globals x) ->
evaluate(q,x)=(r,y) ->Inv x ->Inv y).

Definition payment_transfer_sites (Inv:state 64 F->Prop) (s:state 64 F) lower:=forall en,
reached (function_body guestFn_frame_start) s prologue en ->state_frame en=state_frame s ->
lower<=clock(snd(evaluate(prologue,en))) ->reg en ->
forall site f args x body ls rt r z,creation_transfer_call f=true ->calls_here site f args ->
reached prologue_prefix (prologue_entry en msg) site x ->QJ.entry_call x f args body ls rt ->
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
End QbJD.

Module QbBn.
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
Import QaPL Qf8 Qbl QaA QY QT QU QHp QQ QajH Qab Qac Qag Qaf QJ Qbx QN Qha Q92 Qad Qbk Qao Qata Qau Qae.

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
Import Qba3.
Import QT Qyj QU QbH6 Q1x QaE QHT QaL QQ Qa6 Qab Qeo QeM Qag Q0B Qaf Qan QJ Qbt Qaa QN Qha Qaz Qbv Qao.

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

Import QasR QbH5 QbC7 QbC6 Qbk Qad Qae QdM QeT Qa4.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qjr Qac.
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
End QbBn.

Module QF0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QpM Qli Q4B QW2 Qaw Qas Qco Qbn Qbk Qkf QaE.


Import Qxu.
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
End QF0.

Module QcFY.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Section Transfer.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Theorem transfer_leaf_cache input ctxt s0 k lower p (s t:S) key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start p s ->lower<=clock t ->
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
End QcFY.

Module QaAT.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbk QpR QYw QaQ QgZ Qr2 Qby QQ QN QT Qjt QyN QJR QfA Qaq QZ QbM Qam.
Open Scope N_scope.

Import Qdw Qag.
Import QaWs Qac QaY Qbt Qan QdM QJ Qaf Qaa QeT QeM Qao Qab Qad Qae QU.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.

Import QbBn QF0 QnX QNs Qli QpM Qc8 Qex.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcFY QaG4 QVx Q0s Qd5 Q1H QgP Qai QcT QkF Qnq Qas QG.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start move en ->wrapper_packet_origin start lower move en msg packet ->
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
QJ.entry_call x(strlit "move_ether")args move ls rt ->
reached prologue p move (set_locals ls(dec_clock x)) ->
evaluate(move,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->
Live(set_locals ls(dec_clock x)) ->move_seed (set_locals ls(dec_clock x)).

Lemma move_writer_from_seeds input ctxt s0 k (p:S) lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start prologue p ->wrapper_packet_origin start lower prologue p msg packet ->
(forall s,reached prologue p commit s ->creation_journal_names s log) ->
creation_journal_bounds bs tx log bo arr floor ->
mapped p ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
move_seeds p lower ->cache_prologue_writer Live p lower(strlit "move_ether").
Proof.
intros D Start U P Root Origin Journal Geo Mp Owned Room Sites site x args b ls rt r y At Here Enter Visit Run Flow Time Init.
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(B:b=move)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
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
End QaAT.

Module Qwn.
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
Import Qaw Qit Qas QY QT Qd7 Qd5 QbHP QaXE Qbly QdM Qbn Qor Qap QZ Qaq QbqN QbEx Qpr Qaj Qbg QaK Qak QaE QbS Qa4 QQ QeT Qkn Qab Qai Qbz QcT Qbd QeM Qex QXm Qaf Qan QJ QbI7 Qac Qwm QbZp QbJD QPY Qdw Qhg Qakx QgP Q0s QbSX QS8 Qaa QN Qam QG Qad Qbk Qos Qao QanB QdJ Qdp.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import QnX QaAT Qli Qnq Q1H QkF Qaw QaQ Qac.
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
End Qwn.

Module Q54.
Import QaS Qa2 Qam Qar QaJ QU Qad.
Import QoJ QLk QbL Qbe QbV Qbj QaX Q0s.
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
Import Qaw Qit Qas QY QT Qd7 Qd5 QbHP QaXE Qbly QdM Qbn Qor Qap QZ Qaq QbqN QbEx Qpr Qaj Qbg QaK Qak QaE QbS Qa4 QQ QeT Qkn Qab Qai Qbz QcT Qbd QeM Qex QXm Qaf Qan QJ QbI7 Qac Qwm QbZp QbJD QPY Qdw Qhg Qakx QgP Q0s QbSX QS8 Qaa QN Qam QG Qad Qbk Qos Qao QanB QdJ Qdp.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import QnX QaAT Qli Qnq Q1H QkF Qaw QaQ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Q0s QafL Qwn QaNz.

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
End Q54.

Module Qu8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmU QY QT Qah Qca QiQ QU Qk9 Qtt QdM Qbn Qcm QZ Qaq Qbg QgZ QaK Qep Qa4 QQ QaR Qd2 Qet Qrq QZZ Qt8 Qab Qbz Qh7 Qvg QfA Qan QJ QaY Qbt Qag QkK QdI QgP QeO Qaa QaQ QN QG Qdd Qad Qbs QxX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QaVF Qam2 Q54 Qwn Qli QpM QnX Qae.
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
reached depth_prepare en site x ->QJ.entry_call x f args body ls rt ->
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
End Qu8.

Module QIg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu Qa4 Qay Qaap Qacs Q5t QjC Qqr Qnb Qat QJ QQ QeR QaQ QgP Qfe Qam QkK QdI Qep Qae Qad Qbj Qa2 QZ QU QbK Qab Qak QN QT QHA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qns Q4K Qbl Qag Qac QHC Qan QaY QaW Qah ProtectedGlobal Qab4 Qrn QaO QeM Q5V Qao.
Import Qb7 QbC Qfd Qsk.

Import QKg Q79 Qu8 Qapm Q54 Qam2 QG Qaq QY QZ Qbg QdM Qaa.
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
reached body call q u ->calls_here q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->finish_or_error o ->lower<=clock t ->P sub ->P t).

Theorem account_data_calls input ctxt s0 k (x z:S) site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->dispatch_data_writer f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
calls_here site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reached QG.entry_call start body call ->frame_record ev ->owns fence(w2n first-w2n fence) ->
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
End QIg.

Module QatD.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QkL Qbh QkB QeS Qa3 QqW QuJ Qbd.

Import QIA QoJ Qcg Q5y.
Import pan_commonProps.
Import Qbwm QLk.
Import Q2P QafL Quz QbV QjS.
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
End QatD.

Module QaQj.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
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
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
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
End QaQj.

Module Qc1c.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbI QPq QdI QZw QnZ.
Import QcT Qds QY0 QGA Qep Q9n QadM QgZ.
Import Qaf5 Qagk Qagl.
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
End Qc1c.

Module QcFZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q3j Qg7 Qjb.
Import alignment.
Import Qb9 QaJ Qei QaD.
Import QaX QwK QCq Qoa QJX Qe9 QcV Qcg Qjo QcF.
Import Qeh QaH Qar.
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
End QcFZ.

Module QLu.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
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
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import extra.
Import Qcs QaJ Qar QaoA QaPW Qfd Qsk QbI QbU QaS Qa3 Qb8 Qbe QaD Qnm Qaj Qbv Qah.
Import Qak0 Qaka QaQj.
Import Qc1c QaH QcFZ QahV QxX.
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
End QLu.

Module QKE.
Import QEX QagJ.
Import Qatu Qaw0 Qbn Qhq Qa9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRS Qbg QZ QaK Qac Qaa Qae QHg Qa4 QZf QmU Qjv Qbl Qag Qce Qd2 Qk9 QeR Qbt QHA QbC Qca Qaq Qfc QaC QaI Qaj QY QU Qcm Qah QJ Qan Qaf Qab QQ Qbo QG QN QT QbK QcD Qc7 Qao.

Open Scope N_scope.
Local Opaque evaluate.

Import QZZ QkK QdI Qep QaQ QgP Qfe Qam Qfa Quc QLm QakY QdM QeM Q5V Qhx Qby QgK QaW Qad Qbj Qa2 QCe QCf.
Import Qpl Qatc.
Import Qbl Qaiy QT QafM QvJ Qns Qbo QaK QbC QQ QHC Qab QJ Qag QeR QN Qhl Qao.

Import extra.
Local Opaque evaluate guest_table.
Local Lemma fee_globals {F} f:@fee_entry f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qhl.global_env F (arithmetic_reader 12)).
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


Import Qu8 Q54 Qam2 Qzu Qli QpM QaY.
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
reached dispatch_body en site x ->QJ.entry_call x f args body ls rt ->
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
destruct(QakY.store_value _ _ _ _ Run)as[v V].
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
-- destruct(QakY.store_value _ _ _ _ Run)as[v V].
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
End QKE.

Module QMm.
Import QagJ Quc Qcm.
Import QaK Qbz Qns Qalo QakB QEy Qt8 Q7d Qzu QKE Qarh Qfa Qpl QxX QahV Qak1.
Import QLu.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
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
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
Import QatD QafL QaS Qa3.
Import extra.
Import Qcs QaJ Qar QaoA QaPW Qfd Qsk QbI QbU QaS Qa3 Qb8 Qbe QaD Qnm Qaj Qbv Qah.
Import Qak0 Qaka QaQj.
Section Storage.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).



Theorem code_mark_data x z body ls rt r:
(forall b len,base b len ->owns b len) ->frame_record ev ->
mapped start ->reached QG.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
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
(field=Qfd.transaction_reads \/field=block_reads) ->
(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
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
reached dispatch_body en q u ->QJ.entry_call u f args p ls rt ->
reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qfd.transaction_reads \/tab=block_reads) ->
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
reached dispatch_body en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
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
End QMm.

Module QaHf.
Import QeO Qag Qkn Qd7.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaBb QaY Qwo QbS Qav Q8n QRM QMT QgP Qdw QT QG QQ QJ Qaf Qab Qad QfO Qam Qas Qaw Qbn.
Open Scope N_scope.

Import SourceSemantics.
Import Q2q Qacz Qb7 Qai QdJ Qap QaQ Qfs Qcc Qe4 Qfk Qaa Qan QbC QU Qae QbN.
Import panProps.

Import QadI Qak Qhq.
Import finite_map.
Import string.
Import mlstring.
Import Qbd QxB Q2P QcT QoJ Qcz Qbk.
Import panLang.
Import Qjv QKg Q4K QHC QeR Qbt.
Import QafL QPY QLk Qar QaX.
Local Opaque evaluate guest_table guestAst.

Import Q1n QPY Q1H Qapn.

Import Qu8 Qwn Qazm Qakw QdI QaWp Qa6 Qfa Qabd Q4r Qet Qd2 Qaq Qae Q0s QafL QZ QdJ.
Section Witness.
Variables (start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).

Theorem witness_data input ctxt s0 k lower after depth en (s t:S) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached QG.entry_call start process_child_tail after ->opened_child_layout after ev ->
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
End QaHf.

Module QaCd.
Import Qan.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import QgZ Q1D Qdw Q5A.
Import QxB QLk Qab Qac QPq Q2P QMN Qhg Q4L Qzy QyY Qhr QoJ QcT Qbn QZ Qae.
Import panLang.
Import QPY Qbl QdL Qwx QNK Qag Qbk QZ.

Import QEh Qhq Qc1 Qcx QkF QmB QhU Qik QnX Qli QpM QhY Qcf Qah Qd5 Q1H Qnq Qdo.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Opaque evaluate guest_table guestAst.

Import Qaxt Q1n QgP QRM Qak Qc9 QdJ Qai QG.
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
Import Qzu QG QT QN QU QQ QJ Qaf Qaa Qak Qav Qlf Qcb Qbb Qbv QfZ Qbr Qkz QaV QbG Qan Qbi Qfy QaR QeO QgP QdM QT2 Q9G Qhq Qh4 Qa6 QcS Qao QeM QaQ QdI Qep Qaw Qam Qad Qfe Qbn Qas QZ QY Qab QbN Qbd Qaz QfO Qdw Qa4 Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QaS Qa2 Qam Qar QaJ QU Qad.
Import QoJ QbL Qbe QbV Qbj.

Import Qu8 Qwn Q54 QT2 Q9G Qa6 Q0s QLk QaX Qaq Qae.
Import Qxf QIg QKg Qsk Qan QbC Qb7 Q79.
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
QJ.entry_call u (strlit "htab_set") xs p loc sh ->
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
End QaCd.

Module QNe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzu Qa4 Qay Qaap Qacs Q5t QjC Qqr Qnb Qat QJ QQ QeR QaQ QgP Qfe Qam QkK QdI Qep Qae Qad Qbj Qa2 QZ QU QbK Qab Qak QN QT QHA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qu8 Q54 Qam2 QhK Qfa Qaa Qan Qaj Qaq QY Qbk Qbg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap (en x z:S) site args body ls rt r:
mapped en ->dispatch_order en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached dispatch_body en site x ->calls_here site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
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
End QNe.

Module QJo.
Import Qag.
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
Import Qaw Qit Qas QY QT Qd7 Qd5 QbHP QaXE Qbly QdM Qbn Qor Qap QZ Qaq QbqN QbEx Qpr Qaj Qbg QaK Qak QaE QbS Qa4 QQ QeT Qkn Qab Qai Qbz QcT Qbd QeM Qex QXm Qaf Qan QJ QbI7 Qac Qwm QbZp QbJD QPY Qdw Qhg Qakx QgP Q0s QbSX QS8 Qaa QN Qam QG Qad Qbk Qos Qao QanB QdJ Qdp.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import QnX QaAT Qli Qnq Q1H QkF Qaw QaQ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.


Import Qwn QLk QoJ QzL QbI Qbe QafL Qad Qae.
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
End QJo.

Module Qbju.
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
Import QYQ QaEr Qahh QfE QY QT Qah QHp Qbb Qq1 QQ QJ Qag Qqk Qqy QN Qha Qlm Qad QaS.
Import Qab Qak Qas QaL5 QaL6 Qc1 Qaq Qa4 Qai Qex Qac Qan Qaa QG Qbg QaK.
Import Q8L QaAN QaxM Qor QaW Qxu Qt6 Qbk QZ.
Import QaIQ Qel Qr4 QUg QoT QS8 Qrc Qpr Qaf QdM QeM QeT Qc8 Qbt.
Import Qb5O QgM QaQZ Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem linked_emitter_site input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first (a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->frame_record child ->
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
assert(Fn:body=function_body guestFn_emit_transfer_log)by(rewrite(Qc8.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(linked_start_emitter input ctxt s0 k (set_locals ls(dec_clock x)) y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M
(reached_trans _ _ _ _ _ _ Root Visit) Fr Lo F
(linked_frame_transfer x (set_locals ls(dec_clock x)) child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev) Body).
Qed.
End Qbju.

Module Qc1d.
Import QbZf Qayo Qik Qd0 Qby Qdw Qaw.
Import QQ3 Qgk.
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
Import QYQ QaLl QIc Q8L Q6l Qas QcC Qah Qc8 Qav QdM Qap Qaq QaK Qak Qcv QaE Qe6 QQ Qjv QKw Qex Qaf Qan QJ Qbt Qrl QEF Qaa QN Qha QG Qrc.
Import QQ3 Qgk.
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
Import QYQ QaAN QaxM QIc QaIQ Q8L QaJy Qas Qel QT Qah Qc8 QdM Qor QZ Qaq Qpr QaK Qak QaE Qa4 QQ Qab QeM QoT Qr4 Qex QUg Qaf Qan QJ Qbt Qag Qrl QUO QEF QS8 Qaa QN Qha QG Qrc.
Open Scope N_scope.
Import QFN QxE Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.
Import Qbk Qad Qae.
Theorem cache_emit_frame input ctxt s0 k (x y:S) child floor rv hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log)x ->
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
End Qc1d.

Module QLW.
Import Q5m Qrc.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGE Qhb QnD QaC QZ Qa4 QbM QaK Qa7 QcP Qaa QF7 Qp0 Qc6.
Import QGd QKY QEZ Qjv Qah Qcm QbK Qc8.
Import QsB QgN Qao QVv QNq.
Import QfD.
Import QJw.
Import QY QT Qfc Qaq Qaj Qxd Qai Qex QGk Qjy Qaf QJ Qac Qcn Qow QN QG Qos QRC Qox Q3M.
Import Q4z QQp QZq QeB Qk9 Qd2 Qca Qor Qpr QhK QhA Qty QSX Qfa QQ Qak Qab Qan QBJ.
Import Qrc Qqj QAy.
Import QoT Qd7.
Import Base.
Import panLang.
Import SourceSemantics.
Import QIB QT Qyj QU Qap Qak Q1x Q3C Qq1 QaE QQ QcP Qa6 QeT Qab Qai QeM Q0B Qaf Qan QJ Qbt Qaa QN Qha QG Qaz Qbv Qao QVx.
Import Qp3 Q3L QY Qaq Qbz QaK Qex QNq QoT QeN QdM Qd7 QPT Qb7 Qag.
Import Parameters.
Import extra.
Import QLi QXm Qbg.
Import Qjy QhA Qty QBJ.
Import QRG QVn QQa QGI QGu QdM QbK Qoj QmU QvJ QC9 Qa8 Qav.

Import QwE.
Import Qjg QRC QKf.
Import QeM Q7p Q3X Q6w Qsm Qfc Qox QqN QeT Qkq QcO Qax Qos Q6g Qai QeP Qcn Qow Qd7 QeB.
Import Qac QcP.
Import Qor Qa7.
Import QYx QVv QS8 Qr4 Qpr QZ QoT QaK QQ.
Import QsB QfD QbM Qcj QaC QaY QaF.
Import QeR Qbt Qag Qex QO0 QG QJ Qaf QN QT Qan Qaa Qa4 QbC Qjv QKY Qxd Qaq Qah Qcm.
Import Qaj Qqj QY Q16.
Import QFJ Q7s.
Import QEZ.
Import list.
Import Q1l Qjv QiS Qud Qrk QUJ Q1c Q3Y Q3Z Q30 Q3K Q4M Qsm QqN Qlw Qcm Qah Qaq QG QJ Qan Qaf QN QT Qaa Qhk QaG Qkq SiteEm.
Import QKY QFJ Q6i Q6A Q6V Q7f Q7r.
Import Qxd QZ.
Import QGk QGE QK6 QKM QoT QwE Qos Qpr.
Import Qbju QaQZ Qawm Qar Qas.
Import Qhu Qc1d QNs Qj2 QbZg QS8 Qrc Qc8 Qa4 Qbk Qad Qae Qby Qa2e Qbb0.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem launched_cache_emitter input ctxt s0 k cut x en r fin ev rec (Reg:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start cut ->saved_pair_words QG.entry_call start cut ->
payment_seeds start cut ->
cut<=clock x ->reached QG.entry_call start process_launch_tail x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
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
assert(B:body=function_body guestFn_emit_transfer_log)by(rewrite(Qc8.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp & PtrH & Al & Cap).
destruct(cache_emit_frame input ctxt s0 k _ y ev (rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia) F PtrH Al Cap Body)as(top & Framed & Names).
exact(Heap _ _ hp top (path_mapped _ _ _ _ M Reach) Framed Names Init).
Qed.
End QLW.

Module QLc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QU QZ Qaq QaK QQ QaGr Qd2 Qai Qvg QJ Qq7 Qqk QaQ QG Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate.

Theorem payment_matched_handler {F}(start h t:state 64 F) lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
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
End QLc.

Module QuS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit Qby QY QiQ QU Qbn QgZ Qak Qep QQ Qet Qt8 QJ8 Qab Qai Qaxk QJ QX1 Qq7 Qdw Qhg Q9r QdI QgP Qdx QeO Qaa QaQ QG Qdd Qad Qbk QxX Qdp QzL.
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
reached QG.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
payment_child_context after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
registered last ->caller_table_links after ->caller_table_links last.

Theorem payment_open_links input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QuS.

Module QPm.
Import Qawo Qayo Qr1 Qab.
Import QQ3 Qgk.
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
Import Qik QT Qah Qee Qff Qcm QZ QbM Qaq QaK QaE QbS Qa4 QQ Qex QJ Qac QuX Qrl QUO QEF Qlp QN QaaN QsB Qs2 Qad.
Open Scope N_scope.
Import QFN QxE Qar.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QyN QaW ProtectedGlobal.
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
End QPm.

Module QM9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QazV QaCZ QazS Qawc QadY Qvg Qd2 QaK Qai Qaq QaW ProtectedGlobal Qah QeX QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import QpM QaGr QaNz.
Local Definition handler_cache_keys:=map strlit ["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_cache_return (start h t:S) lower child msg rv bs arr tx fence first packet:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->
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
End QM9.

Module Q38.
Import QEX Qpl.
Import Qt8 QEy.
Import QLu QxX.
Import Qxf QMm Qfd QcT.
Import QaHf Qsk.
Import QaCd Qaw Qas Qaz.
Import QIg.
Import QNe QtW Qet QhK Qav Qdx QZ.
Import QdM.
Import QKE Qns QmU Qtt Qcm Qao Qah.
Import Qan.
Import Qu8 QkK QdI Qep Qk9 QJ Qbt Qca Qh7.
Import Qsd Qfa.
Import QJo Qnq.
Import Qwn.
Import QnX.
Import QaAT Qd5.

Import Qcn Qhu QLW Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qit QY QT Qca QaW QiQ QU Qps Qav Qbn Qbg QgZ QaK Qak Qep QQ QaR Qd2 Qet Qrq Qab Qai Qbz Qh7 Qvg QgK QyN QJR QfA QJ QaY Qac Qag QLc QuS Qq7 QCw Qdw Qhg QBS QkK QdI QgP Qdx QeO Qaa QaQ QGl QN QG Qdd Qad Qbk Qbs Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QF0 QFO QpM Qli.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QNs QPm Qa4 Qex QM9 Qam Qaq.
Section Tail.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache := (QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached QG.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached QG.entry_call start prepared post ->lower<=clock last ->active_child post frame ->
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
reached depth_prepare depth site x ->QJ.entry_call x (strlit "set_delegation") args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->finish_or_error o ->
lower<=clock y ->active_child call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached process_child_tail after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body en ->
active_child en frame ->Data frame en ->
ordinary_recipient_cells en msg bs /\
forall gate,reached dispatch_body en dispatch_alloc gate ->Data frame gate ->dispatch_warm_header gate frame msg).

Lemma depth_cache_return input ctxt s0 k (after depth finish:S) frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->Covered ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
a last Qfd.transaction_reads fn setloc out result CoverR Rec MapA (or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qfd.transaction_reads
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
payment_seeds start lower ->creation_journal_bounds bs tx log bo arr floor ->
wrapper_packet_origin start lower process_child_tail after msg packet ->
(forall z,reached process_child_tail after (function_body guestFn_modify_state_commit) z ->creation_journal_names z log) ->
reached QG.entry_call start process_child_tail after ->opened_child_layout after frame ->gas_cell after frame 112=Word msg ->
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
(Qbg.reached_byte_order _ _ _ _ At) Initial).
+ exact(fields_same after post frame Initial Same (reached_domain _ _ _ _ At)
(Qbg.reached_byte_order _ _ _ _ At) Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached depth_prepare depth dispatch_body en ->dispatch_order en(frame+n2w 112)%w).
{ intros en Hit.
destruct(raised_transaction_cut _ _ _ U P)as(Up & Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
refine(opened_slot_order_at_dispatch start after depth en lower frame _ M0 _ Up Pp
(reached_trans _ _ _ _ _ _ Root Prep) _ Layout0 To Eq Hit _).
- rewrite Init;exact(Qav.declaration_base _ _ _ D).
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
rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
refine(fields_same finish post frame Gf Same _ _ (Ff eq_refl)).
-- rewrite Df,Dom;exact(reached_domain _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End Q38.

Module QaDl.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QaDl.

Module QaDm.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QG.

Open Scope N_scope.

 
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
End QaDm.

Module QaZB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QapP QFo Q1g QT QU QeN Qfm Qbf QbF QcY Qeq Qb1 QbA QQ QaR QdF Qab QaN QaB Qble QJ Qac QN QaF.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qgu Qkd Qdm QgD QjJ QmD Qcj QjH QgU QeN Qag QbAB.


Import QhW QaDm.

Import QaKL QYy QiR QaT QcY Qaj Qfm Q6Z Qb1 Qur.
Lemma returning_dispatch_edge {F}(head x b last:state 64 F) pc rv lower (Live:state 64 F->Prop):
let a:=frame_call_state(before_selection(dec_clock x))pc in
let z:=leave_dispatch(dec_clock x)b pc in
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Qb1.driver_prefix head x ->live_history Live head x ->enters_loop frame_guard x=true ->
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
End QaZB.

Module Qarp.
Import QaZB QaAs Q6Z.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End Qarp.

Module Qbb4.
Import QYn.
Import Qb5V QhY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QazV QaCZ QazS Qawc QadY Qvg Qd2 QaK Qai Qaq QaW ProtectedGlobal Qah QeX QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import QpM QaGr QaNz.
Import Qas QT Qd5 QKR QB3 Qre Qa4 QQ Qab QeM Qan QJ QayP QaIf Q5B Qdw QN Qam Qad Qao QadY Qdp.
Open Scope N_scope.

Import alignment.

Import Qamg QaeW Qc1 Qahd QaP QmL QIe Q8T.

Import Q7Z QaDW QFO Qli Qik.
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
(QaIf.journal_before_transaction s bs pl rows n bo arr tx log address (BuilderKeyBuffer buf)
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
End Qbb4.

Module QaKR.
Import QaZB QaAs Q6Z.
Import Qa7o QpP.
Import Qan.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_branches (s:S) :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->payment_origin G s a lower ->G a ->
(forall q args x body ls rt v z,reached QgU.epilogue_call a q x ->
calls_here q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->state_frame call=state_frame a ->G call ->G z) /\
(forall ep,evaluate(QgU.epilogue_call,a)=(None,ep) ->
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
End QaKR.

Module Qas3.
Import Qa7o QpP.
Import Qan.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Import Qaw Qit Qas QT Qd5 Qbn QKR QB3 Qre QQ Qab QeM Qan QJ Qii QaCc QaQ2 QaT8 QGF Q5B Qdw Qhg QN Qao QadY Qdp.
Open Scope N_scope.

Import alignment.
Import Qbb4 Q7Z QaKR QayP.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End Qas3.

Module Qc1e.
Import Qdp.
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
Import QaAP Qamg QY Qd5 Qr7 QZ Qaq Qjm Qqy QN Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).


Import QVW Qbfv Qas3 Qwm Q7Z Qli Qcx QhY Q5B Qre Qas Qit QQ Qan QaH Qbk.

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
End Qc1e.

Module QdAS.
Import QY.
Import Qa7o QpP.
Import Qan.
Import QU QN.
Import QaT Qbf QJ Qab.
Import Qff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qit Qah Q5Y Qur QbM QaK QQ QaR QaN Qer Qac QtJ Qwm Qlp Q5X Qdw Qhg QBT QN QaF Qad Qbk Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QavP Qb1 QdF QbA QbF Qmq QcY QiR QaB Qct Qaa Qaf Qac Qae Qaq QaF QaN.
Import QmD.
Import HostMemory.
Import Q38 QpM QnX Qik QF0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Import Qaw Qit Qas QT Qd5 Qbn QKR QB3 Qre QQ Qab QeM Qan QJ Qii QaCc QaQ2 QaT8 QGF Q5B Qdw Qhg QN Qao QadY Qdp.
Open Scope N_scope.

Import alignment.
Import Qbb4 Q7Z QaKR QayP.

Import QYn QhU Qii Qad Qli Qcx Qamg QrA QcFX QFO QpM Qbfv Qit.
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
evaluate(QgU.epilogue_call,a)=(None,ep) ->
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
End QdAS.

Module QcF0.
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
Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qr1 QaUZ Qaz0 QaP Qby QaW QmL.

Import QaDT Qc5 Qa2Y Qaq QjD QY QaCF Qbfv QJ ProtectedGlobal QU Qah Qd0.
Import Qae QZ.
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
End QcF0.

Module QaNK.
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
Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.


Import Qah Qik.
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
End QaNK.

Module QaWS.
Import Qad QpM Qqk QZ Qap.
Import Qae Qaq QaF QaN.
Import Qgh Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjH QdM QSB QGY QcX Qbf QbM Qaq QaK QbS Qa4 QbC QQ QkI Qgc Qab Qer Qan QJ QaY Qbt Qac Qag QbA4 QtJ Qdw Qaa QN QIV QkS QbK Qdp.
Import Q2c QlY Qa7 QH6 QKL Qa4u.
Import Qbff QapA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qbfm QHy Q0E QG.
Import QT QU Qvx Q0q Qbfn QZK Qbfo QZ0 QeM QI0.
Import extra.
Import Q38 QpM QnX Qik QF0.
Import Qah Qbk Qqk.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
mapped en ->reached QcX.finish_body en p x ->
scratch_frame x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & _).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (p,x) (proj1 Mx)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) QcX.finish_body en p x (proj1 M) eq_refl At)) _ _ E).
Qed.

Definition ordinary_finish_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
evaluate(QcX.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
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
assert(Time:forall p x o y,reached QcX.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QlY.preserves_lexical_phrase QcX.finish_body en P QcX.finish_body).
{ refine(lexical_finish_effects QcX.finish_body en P M Move _ _ _ _).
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
End QaWS.

Module Qa2g.
Import Qwm Qdp.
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
Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QaNK QHy QaWS QnX QF0 Qah Qik.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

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
+ rewrite B,<-(f_equal (@be _ _)Close:be done_=be y),Bi,(Qbg.reached_byte_order _ _ _ _ Visit);reflexivity.
+ now rewrite Globals.
+ split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_deposit_heap entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step & A & I & W).
split.
+ exact(registered_table_heap_frame entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+ exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End Qa2g.

Module Qc1f.
Import QaF QaN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Ql2 Qq9 QmF QZ QqE Qc9 Qac QbL QkL QN Qam Qar Qh1 Qok Qad QbV Qdo.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst guest_table.


Import Qcx QkF QkM Qew QaH QaQ.

Import QmB Qah QaW QU Qkr ProtectedGlobal QaeC QQ QY Qdh Qap.
Import pan_commonProps.


Import Q8T QyN Qang.
Import list.


Import QaAt QanV Qbh QJ Qac Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QazV QaCZ QazS Qawc QadY Qvg Qd2 QaK Qai Qaq QaW ProtectedGlobal Qah QeX QU QaA QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import QpM QaGr QaNz.
Import Qas QT Qd5 QKR QB3 Qre Qa4 QQ Qab QeM Qan QJ QayP QaIf Q5B Qdw QN Qam Qad Qao QadY Qdp.
Open Scope N_scope.

Import alignment.

Import Qamg QaeW Qc1 Qahd QaP QmL QIe Q8T.

Import Q7Z QaDW QFO Qli Qik.
Import Qa9E Qgh Qc5 QhY Qaw.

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
End Qc1f.

Module QcqH.
Import QU Qaq Qgh Qc5 Qae.
Import Qr1 QaZw QaE.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qa3 QY QT QaW QZ Qdh QQ Qa9E QaN QbL Q0q Qdw Qads QN Qam Qar QaF QaJ Qad Qgo Qbe QaS Qd4 Qb2 Qdp.
Open Scope N_scope.

Import QaIa.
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
End QcqH.

Module QcF1.
Import Qad QpM Qqk QZ Qap.
Import Qae Qaq QaF QaN.
Import Qgh Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjH QdM QSB QGY QcX Qbf QbM Qaq QaK QbS Qa4 QbC QQ QkI Qgc Qab Qer Qan QJ QaY Qbt Qac Qag QbA4 QtJ Qdw Qaa QN QIV QkS QbK Qdp.
Import Q2c QlY Qa7 QH6 QKL Qa4u.
Import Qbff QapA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qbfm QHy Q0E QG.
Import QT QU Qvx Q0q Qbfn QZK Qbfo QZ0 QeM QI0.
Import extra.
Import Q38 QpM QnX Qik QF0.
Import Qah Qbk Qqk.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Import QT Qo5 QU QdM QbM Qaq Qa9e Qabt Qaj QaK Qa4 QQ QOy Qgc QaN QeM Qbp QJ QaIa Qq7 QZK Qdw Q3v Q0L Qads Qbh QN Qam QqF QaF Qad Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Import QaWS.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case (call:S):=exists len cap,has_word call(strlit "n")len /\
eval call(gas_load(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0 /\w2n len<=w2n cap.

Lemma ordinary_retdata (x z:S) args body ls rt r ev:
mapped x ->active_child x ev ->frame_record ev ->empty_word x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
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
destruct(QqF.entry_sok x _ args _ ls rt (proj1 M) Enter (strlit "n") One ltac:(vm_compute;reflexivity))as(val & N & Shape).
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
destruct(QbLU.retdata_arguments x _ _ ls rt (proj1 M) Enter)as(src & size & Args & _ & N2).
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
End QcF1.

Module QcF2.
Import Qad QpM Qqk QZ Qap.
Import Qae Qaq QaF QaN.
Import Qgh Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjH QdM QSB QGY QcX Qbf QbM Qaq QaK QbS Qa4 QbC QQ QkI Qgc Qab Qer Qan QJ QaY Qbt Qac Qag QbA4 QtJ Qdw Qaa QN QIV QkS QbK Qdp.
Import Q2c QlY Qa7 QH6 QKL Qa4u.
Import Qbff QapA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.

Import Qbfm QHy Q0E QG.
Import QT QU Qvx Q0q Qbfn QZK Qbfo QZ0 QeM QI0.
Import extra.
Import Q38 QpM QnX Qik QF0.
Import Qah Qbk Qqk.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaDl.
Import QgU QaIK Q4g Qpj QjH QDw Qarp Qcz Qqt.
Import QaWS QcF1.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
forall site f args x body ls rt r z,finish_allow f=true ->lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
End QcF2.

Module Qb60.
Import Qr1.
Import Qit Qdp.
Import QpZ.
Import Qa2g Qbff.
Import QadY QB3 Qao.
Import Qas3 Qd5 Qas Qaw Qbn.
Import Qc1f QcqH Qb6z Qc5 QkC Qii QdM.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.
Import QcF2 QcF1 QnX QMr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with (pub:S->Prop)(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach QcX.finish_body en site x ->calls_here site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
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
(forall call,reached QcX.finish_body en (function_body guestFn_create_finish) call ->pub call ->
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
rewrite(QMr.retdata_parent_read call ev 216 _ Mx Placed Active ltac:(cbn;auto) Empty)in Read.
injection Read as <-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End Qb60.

Module Qc1g.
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
Import QJl QzB QLU QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QnI QsO Qnz Qt9 Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD.
Open Scope N_scope.
Import QNo Qgh Qvx Q23 QAs QNO QFe Qau QaF QaN Qb2 Qar Qia.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import QyB.
Lemma creation_record_locals {F}(e sn:state 64 F) rec kind pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 16=panSem.Word kind ->gas_cell e rec 40=panSem.Word pm ->
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->
has_word sn(strlit "kind")kind /\has_word sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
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
End Qc1g.

Module Qc1h.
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
Import Qaw Qit QaAP QaDT Q7w QaaR QV1 Qaa3 Qaa4 QZ8 Q0r Qc1 QmL Qas QY QT QU QJj Qd5 Q1K QxC QN5 QjD QcX Qr7 QZ Qaq QpW Qdl QaK Ql5 QiL QQ Qbz QJ Qac Qag QaBe Q0t QaD5 QaMb Q5B QYS QaMQ QaNF Qhf QkA QN QbD QhV Qdp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qr1 QaUZ Qaz0 QaP Qby QaW QmL.

Import QaDT Qc5 Qa2Y Qaq QjD QY QaCF Qbfv QJ ProtectedGlobal QU Qah Qd0.

Import QJI QaQ QVW.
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
End Qc1h.

Module Qc1i.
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
Import Qaw QlA QaSJ QaaR QaDX QagL Qc1 QmL Q3p QNX Qgu Qas QY QT QU Qd5 QjD QcX QZ Qaq QaK QQ QJ Qac Qag QaBe QaUa Q7O Q0t QHy QapA Qwm QYS Qhf Qi0 QaH Qqy QN Qam QbD QhV Qs0 Qad Qbk Qdp Qae.
Import Qaz Q8Q.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.

Import QYU Qazk.
Lemma normal_creation_clean (en mid last:T) child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
evaluate(QcX.finish_body,en)=(result,last) ->lower<=clock last ->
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
End Qc1i.

Module Qc1j.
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
Import Qaw QlA QaSJ QaaR QaDX QagL Qc1 QmL Q3p QNX Qgu Qas QY QT QU Qd5 QjD QcX QZ Qaq QaK QQ QJ Qac Qag QaBe QaUa Q7O Q0t QHy QapA Qwm QYS Qhf Qi0 QaH Qqy QN Qam QbD QhV Qs0 Qad Qbk Qdp Qae.
Import Qaz Q8Q.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.

Import QYU Qazk.

Import Qc1g Qc1h Qc1i Qbfv Qr1 Qa7 Qbff Q7w Qc5 QC0.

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
evaluate(QcX.finish_body,en)=(result,last) ->lower<=clock last ->
lreach QcX.finish_body en creation_finish_prefix sn ->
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
End Qc1j.

Module QcF3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qik Qcx QRH QarV QP1 QbnC QMv QY Qah QMy Qiy QdR QaT Qatx Qih QaK Qcq Qdh QQ QcQ QbO Qab QJ Qac Q09 QN Qam QG Qad Qay.
Import Qvb QhU QGm Qkf QpP QkM Qyb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

Import QE7 QhY Qhf.

 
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
End QcF3.

Module Qc1k.
Import QjA.
Import Qbjp Qdh Qads.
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
Import QbP QGm Q5C Q25 QT QU QI0 QdM Qnz Qaq Qih QaK Q44 Qmg Qa4 QKc QQ Qgc Qt6 QeM Q4v Qan QJ QGF Qdw Qhf QN Qa7 Qa4e Q1V QFe Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qct Qbad QaOw.
Import extra.
Import SourceSemantics.

Import Qaw Qit Qc1 Qas QbM QdP QxZ QLx Qhq QaH Qaz QaJ.
Import QcF3 QpP Qli Qyb QKS.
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
End Qc1k.

Module Qa3q.
Import Qa3 QaH.
Import QaS Qa2 Qam Qar QaJ QU Qad.
Import QoJ QLk QbL Qbe QbV Qbj QaX Q0s.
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
Import Qaw Qit Qas QY QT Qd7 Qd5 QbHP QaXE Qbly QdM Qbn Qor Qap QZ Qaq QbqN QbEx Qpr Qaj Qbg QaK Qak QaE QbS Qa4 QQ QeT Qkn Qab Qai Qbz QcT Qbd QeM Qex QXm Qaf Qan QJ QbI7 Qac Qwm QbZp QbJD QPY Qdw Qhg Qakx QgP Q0s QbSX QS8 Qaa QN Qam QG Qad Qbk Qos Qao QanB QdJ Qdp.
Open Scope N_scope.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Parameters.

Import QnX QaAT Qli Qnq Q1H QkF Qaw QaQ Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guest_table guestAst.

Import Q0s QafL Qwn QaNz.


Import Qdh QIl Qarn Qhq QAU Qad.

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
End Qa3q.

Module QdAT.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.
Import Qa5v.
Import QcF3.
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
End QdAT.

Module QdAU.
Import QjA.
Import Qbjp Qdh Qads.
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
Import QbP QGm Q5C Q25 QT QU QI0 QdM Qnz Qaq Qih QaK Q44 Qmg Qa4 QKc QQ Qgc Qt6 QeM Q4v Qan QJ QGF Qdw Qhf QN Qa7 Qa4e Q1V QFe Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qct Qbad QaOw.
Import extra.
Import SourceSemantics.

Import Qaw Qit Qc1 Qas QbM QdP QxZ QLx Qhq Qaz QaJ.
Import Qc1k QdAT QpP Qli QpM Qik Qby.
Import QbkQ QbMm QbW1 Qa5v Q3y Qdw QaH Qar Qam QQ QG QN QJ Qaf Qaa Qab Qan Qa7 QU QdM QY Qaq Qae QaG Qad QT.
Open Scope N_scope.
Import Qa5v Qatw QbW Qi9 QaK Qnz Qah QaBy.
Import Qb3u Qa4e QKS QFe QZ Qax Q3z.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.


Import Qbjp Qa3o Qr1 Qaa Qae Q4l QC0 QyB QbS QjA Qads Qhq.
Section Body.
Context (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma ordinary_success (start en x z:state 64 HostMemory.HostMemory) child rec parent prev site args body ls rt r:
finish_entry_facts en child rec parent prev ->
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->
lreach (function_body guestFn_finish_child) en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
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
apply andb_true_iff in OK as(Closed & Check);exact(Qah.run_keeps_key key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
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
End QdAU.

Module Qc1l.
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
Import QJl QKL Qa7 QxW QdS QAl Qdy Ql8 QjD Qrh QsO Qnz Qwu QY QmE Qaq QaK Qan QdP QdZ QQ Qct QbM Qad QN QT QJ Ql5 QU Qab Qaa Qci QbE QgD.
Import QNo QaZ QzB QyB Qac.


Import Q7t QLU QUY Qt9 QnI.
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
pose proof(Qa7.lr0(function_body guestFn_finish_child)e)as P.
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
pose proof(read_cell_word _ _ _ _ (QU.increment_eval y _ _ (n2w 160) K) E)as W
end.
injection ATest as <-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+ apply bool_decide_spec in Z;subst err;exact W.
+ vm_compute in Failed;discriminate.
Qed.
End Qc1l.

Module Qc1m.
Import Qan.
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
Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qr1 QaCF Qby Qab Qaa Qa7 QKL QcX QjD Q44 Q6B Qbg QEc.
Import Qb6A Qgo QY Qb2 Qxt Qgn.
Import Qc1l.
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
lreach QcX.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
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
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & _ & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(merge_creation_clean en x site args kid A At Here Arm). }
destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & _ & Keys & -> & _).
unfold gas_cell in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L & Cov).
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
pose proof(mapped_preserved _ _ _ _ Run S)as Y.
assert(B:be (set_var (strlit "empty") v ds)=be mid).
{ rewrite Byte,(QEc.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)). }
exact(conj(switch_caller mid (set_var (strlit "empty") v ds) Y X B Mem Keys L)(covered_switch dir tx lo owns mid (set_var (strlit "empty") v ds) Y X B Mem Keys Cov)).
- exact(conj(switch_caller en ds M X Byte Mem Keys Links)(covered_switch dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qc1m.

Module Qc1n.
Import Qan.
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
Import Qit Qas QgU Qd5 QKR Qre QQ Qac QaIf Q5B QpP QN Qam Qad Qdp.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qr1 QaCF Qby Qab Qaa Qa7 QKL QcX QjD Q44 Q6B Qbg QEc.
Import Qb6A Qgo QY Qb2 Qxt Qgn.
Import Qcx Qi0 Qyb.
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

Import Qc1l.
Lemma success_packet_gap {F}(en x:state 64 F) site args rec parent msg:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell en rec 0=panSem.Word parent ->(forall prev,packet_cache_gap msg en [(parent,prev)]) ->
lreach QcX.finish_body en site x ->calls_here site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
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
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
destruct(finish_incorporate_message_reach en x site args At Here)as[Arm|(ds & _ & Mem & Switch & Keys & -> & _)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->gas_cell x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(merge_creation_clean en x site args kid A At Here Arm). }
destruct(finish_incorporate_creation en x site args At Here Arm)as(sn & mid & ds & v & Lex & E & Ch & Run & _ & Mem & Switch & Keys & -> & _).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite (Switch rec parent Cur Slot)in Active;injection Active as <-.
unfold gas_cell in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(state_frame sn));now rewrite E).
refine(switch_gap mid _ msg _ (mapped_preserved _ _ _ _ Run S) X _ Mem Keys (Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(QEc.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym E)).
- rewrite (Switch rec parent Cur Slot)in Active;injection Active as <-.
exact(switch_gap en ds msg _ M X Byte Mem Keys (Old prev)).
Qed.
End Qc1n.

Module Qc1o.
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
Import Qaw QlA QaSJ QaaR QaDX QagL Qc1 QmL Q3p QNX Qgu Qas QY QT QU Qd5 QjD QcX QZ Qaq QaK QQ QJ Qac Qag QaBe QaUa Q7O Q0t QHy QapA Qwm QYS Qhf Qi0 QaH Qqy QN Qam QbD QhV Qs0 Qad Qbk Qdp Qae.
Import Qaz Q8Q.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.

Import QYU Qazk.

Import Qc1g Qc1h Qc1i Qbfv Qr1 Qa7 Qbff Q7w Qc5 QC0.

Import QcF0 QaaR.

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
lreach QcX.finish_body en creation_finish_prefix sn ->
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
End Qc1o.

Module QbJE.
Import Q35.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qit Qas QT QU Qd5 Qbn Qhx QQ Qab QaIL QcT QJ QaY QaHd Qwm QUP QaDZ Qdw Qhg Qaa QN Qam Qbk QaS Qdp.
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
End QbJE.

Module QdAV.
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
Import Qaw Qfy Qit Qh4 Qas QY QT QL9 Qd5 Qbn QcS QZ QQ QR9 Qab QaY Qac Qwm QWN Qq7 QWZ Qdw QWA Qhg QR3 Qam Qaz QaJ Qad Qbk QaS Qwx Qdp.
Import QbiK Qbp5 QaQ Qhq Qae.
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
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qfy.active_key_region).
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
End QdAV.

Module QdAW.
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
Import Qaw Qit Qas QT Qzy QyY QU Qd5 Qbn QQ Qab QcT QJ QaY Qwm QUP Qdw Qhg QRV QEh Qad Qbk QaS Qwx Qdp.
Import Qam Qac.
Import QbiK Qbp5 QaQ Qhq Qae.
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
End QdAW.

Module Qb61.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qacz Qaw Qas QU Q1n Q8n Qbn Qap Qak QQ Qab Qai QcT Qaf QJ QrJ QRM Qdw Qapn Qaa QN Qam QG QadI QdJ Qe4 Qfk.
Import Qbk Qad Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem ordinary_read_low (Choice:creation_read_root deploy) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val (watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start deploy en ->reached QG.entry_call start deploy en ->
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
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.Qapn.pre_getter_checked])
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
End Qb61.

Module QbJF.
Import QdAV QdAW Qb61.
Import QrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qit Qas QT QU Qd5 Qbn Qhx Qap Qak QQ Qcz Qab Qai QaIL QcT QJ QaY QP7 QQR Qa0Y Qwm QUP QaDZ Qdw Qhg QaBb QgP Qapn Qaa QDT QG Qad QaS QdJ Qdp Qae.
Import Qxf QW4 QW0 Qaz.
Import Qlf.
Open Scope N_scope.

Import alignment.
Import QZ QY.

Import Qb6y QcfF Q35 Qcqr Qam QN.
Local Opaque evaluate guest_table guestAst.

Theorem ordinary_accounts_low input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b n ->owns b n) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->
journal_code root ->under_output start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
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
End QbJF.

Module QbBo.
Import QhY.
Import Qby Qde.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QbL QaJ Qeh.

Import QaZw Qr1 QaIa Qads Qdw Qdp QdE Q5C.
Import Qa3o QaCF.
Import QuW Qayo Qas Qaw QnR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qar QHq Qcx QkF Qli QpM QmB QhU QI5 QW2 Qdo.
Import Parameters.


Import Qa3q Qarn Qc1 Qhq.
Import Qa5v.

Import Qbj Qc9.
 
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
End QbBo.

Module QblW.
Import QbJE QbJF Qazm Qik.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qaw Qas QQQ Qd5 Qav Qbn Qap Qak QQ Qai QcT QJ QHy Qa7m Qa0Y QrJ QN QG Qaz QdJ.
Import QRP QabQ Q35 QaHd QaLF Qdw QaQ Qam QU Qc1 Qhq.
Import QT Qdp.
Import Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.


Import QbBo Qa2g QnX Qaam Qik Qc9 Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import QYU QcX Qc9 Qdp.
Definition ordinary_setter_low (start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=
caller_table_links y /\
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
(forall world,witness_cache_after_workspaces start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory y a=memory x a).

Theorem ordinary_setter_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b size ->protected b size) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names en log ->

under_output start QcX.finish_body en ->
reached QG.entry_call start QcX.finish_body en ->w2n msg+176<=w2n packet ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower
(ordinary_setter_low start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut (Reg & Links).
assert(J:journal_code QcX.finish_body)by(split;reflexivity).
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
End QblW.

Module Qc1p.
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
Import Qaw QlA QaSJ QaaR QaDX QagL Qc1 QmL Q3p QNX Qgu Qas QY QT QU Qd5 QjD QcX QZ Qaq QaK QQ QJ Qac Qag QaBe QaUa Q7O Q0t QHy QapA Qwm QYS Qhf Qi0 QaH Qqy QN Qam QbD QhV Qs0 Qad Qbk Qdp Qae.
Import Qaz Q8Q.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.

Import QYU Qazk.
Import QblW Qc9 Q8Q.
Lemma normal_creation_words (start en mid last:T) child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(QcX.finish_body,en)=(result,last) ->lower<=clock last ->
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
End Qc1p.

Module QdAX.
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
Import Qaw QlA QaSJ QaaR QaDX QagL Qc1 QmL Q3p QNX Qgu Qas QY QT QU Qd5 QjD QcX QZ Qaq QaK QQ QJ Qac Qag QaBe QaUa Q7O Q0t QHy QapA Qwm QYS Qhf Qi0 QaH Qqy QN Qam QbD QhV Qs0 Qad Qbk Qdp Qae.
Import Qaz Q8Q.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import QbI QaPa QagL QaoK Qaiy QY QT QU QZ Qaq Qbg QaK Qa4 QQ QpR Qab QcT QJ QaY Qag Qwm Qdw Qaa QaQ Qam Qs0 Qad Qbk Qdp Qae.

Import QYU Qazk.
Import QblW Qc9 Q8Q.
Import Qc1p Qaal Qr1 QaCF QaDW Qcx QpM QpP QhU Qik Qby ProtectedGlobal Qah QjD Qd0.
Lemma returned_merge_inputs (start en sn mid last:T) parent child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop):
mapped en ->active_child en child ->frame_record child ->history_order en child ->
caller_table_links en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower history_setter_cells ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (history_setter_heap bs arr tx msg fence first) ->
history_setter_at bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower (ordinary_setter_low start bs) ->
evaluate(QcX.finish_body,en)=(result,last) ->lower<=clock last ->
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
End QdAX.

Module QdAY.
Import QcF0 QYz Qbfv.
Import Qr1 Qb6A QcFv Q6B Qbg QEc.
Import Qb60.
Import Qit Qdp.
Import QpZ.
Import Qa2g Qbff.
Import QadY QB3 Qao.
Import Qas3 Qd5 Qas Qaw Qbn.
Import Qc1f QcqH Qb6z Qc5 QkC Qii QdM.
Import Qgu Qb1 QbF Qag.
Import QdZ Qan QbC Qgc QZ0 QeM.
Import QSB QGY QH6 QKL Qa7 QZK Qbfo Qbfm Q0E Q0q Qbfn Qvx QI0.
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
Import Qaw Qit QmL QNX Qas QY QjH QgU QU Qd5 QjD QcX Qpj Qc6 Qbf QbF Qdl Qa4 QbA QQ QaR Qab Qer QJ Qac Qaz0 Q4l Qr1 QaD5 QtJ QGF QapA QoC QmD QaOx Qqi QpP Qdw Qaa QN Qam Qdp.
Import QaLF QaHd QG Qap Qbn.
Import Q35.
Import Q0t QYS Qhf Qi0 Qaq.
Import QHy QV1 QaY Qc1 QaQ Qae Qbk QaK QT.
Import Qazk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.


Import QWg QbBb QC0 QR8 QUY QzB QKj Qa4u QqB Qaev Qd7 Qai Qae Qak QdP.
Local Opaque guestAst.
Import QcF2 QcF1 QnX QMr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc1j QYU.
Import QdAU Qbjp QpP Qas Qaw Qaz.
Import Qc1m.
Import Q4l.
Import Qc1n.
Import Qc1o QaaR Qbff Qs0.
Import QdAX QblW QpM Qcx.
Section Driver.
Variables (start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QnX.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_rows_at_entry en child rec parent prev result last:
evaluate(QcX.finish_body,en)=(result,last) ->lower+1<=clock last ->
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
(forall site x args ls,lreach QcX.finish_body en site x ->calls_here site(strlit "state_restore")args ->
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
pose proof(Qbg.reached_byte_order _ _ _ _ Path)as Byte.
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
- rewrite (proj1 QYz.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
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
rewrite Byte,(QEc.evaluated_byte_order _ _ _ _ Run).
exact(f_equal (@be _ _)(eq_sym Eq)). }
split;[exact(covered_same _ _ _ _ x call eq_refl (proj1 Site))|].
intros kid A;unfold active_child in A;rewrite Active in A;injection A as <-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en (fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_ & _ & _ & _ & _ & _ & _ & _ & _ & M & Active & Cur & _ & ReadParent & _).
assert(Prefix:forall sn mid,lreach QcX.finish_body en creation_finish_prefix sn ->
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
- rewrite (proj1 QYz.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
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
End QdAY.

Module QbJG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.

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
End QbJG.
