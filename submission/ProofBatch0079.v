From Candidate Require Import ProofBatch0071 ProofBatch0067 ProofBatch0043 ProofBatch0042 ProofBatch0030 ProofBatch0013 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0015 ProofBatch0005 ProofBatch0009 ProofBatch0069 ProofBatch0038 ProofBatch0078 ProofBatch0068 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0011 ProofBatch0001 ProofBatch0029 ProofBatch0018 ProofBatch0060 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0037 ProofBatch0059 ProofBatch0008 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0003 ProofBatch0007 ProofBatch0054 ProofBatch0051 ProofBatch0024 ProofBatch0023 ProofBatch0016 ProofBatch0045 ProofBatch0046 ProofBatch0026 ProofBatch0035 ProofBatch0036 ProofBatch0053 ProofBatch0063 ProofBatch0072 ProofBatch0052 ProofBatch0049 ProofBatch0074 ProofBatch0076 ProofBatch0070 ProofBatch0025 ProofBatch0073 ProofBatch0077 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0065 ProofBatch0041 ProofBatch0061 ProofBatch0056 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0019 ProofBatch0027 ProofBatch0020 ProofBatch0062 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qcbz.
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
Import Qamv Qal1 QRv QLj Qbw QOA Qajk QNa QJA QaG Qad Qae QU QJ Qaf QaJ QIk Qaa Qac QQ QN QT QZ QY.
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
End Qcbz.

Module QHo.
Import Base Classical.
Import words.
Import panSem.
Import QvF Qri QaD QcF Qe9 Qei Qam Qg7 Qad Qae QU Qb9 Qe8 QcV QY.
Open Scope N_scope.

Import Qv4 QlN Qcw Qt3 Qaf1.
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
End QHo.

Module Qa6Z.
Import Base Classical.
Import words alignment.
Import panSem.
Import string.
Import mlstring.
Import Ast.
Import Parameters.
Import QvF QlN QHo Qv4 Qam Qei QaD Qhw Qt3 Qcw QbI QT Qad QU QY QQ Qae.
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
End Qa6Z.

Module Qdhx.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qcbz Qnt.
Import Qa6Z.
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
End Qdhx.

Module Qa9v.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qcbz Qnt.
Import Qdhx.
Import Qa6Z.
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
End Qa9v.

Module QaEm.
Import Base Classical.
Import words.
Import panSem.
Import Qcw QfI QkV Qtj Qam QY QaCt Qse Qar QlV Qnt QIk Qb2.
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
End QaEm.

Module Qbbg.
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
Import QRv QlV Qnt QU QO5 QQ Qab Qcz Qac QN QT QJ Qaf Qaa QbI Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QayX QiB Qt3 QfI Qcw Qby QG Qey.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QRv.loc "ad";Const(n2w 0)]))write_lookup).
Import Qar QY QaEl QaCt.
Import Qa9v QaEm Qse.
Theorem storage_add_registered_directory_prefix {F} X(initial s0 s t:state 64 F)hp rows R out acc key ret segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial add_body s ->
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
cbn[ProofBatch0071.QRv.loc extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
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
End Qbbg.

Module Qdhy.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qcbz Qnt.
Import Q5U Qjz.
Theorem storage_insert_region_origin {F} X(s0 s t:state 64 F) heap rows R out rec0 r0 key w ret:
let a0:=table_arrays_at r0 in
xgroup_inv X s0 s heap rows R out ->rows rec0 r0 ->
resident_table_query(table_address r0)heap(array_keys a0)(array_nodes a0)(array_order a0)(array_capacity a0)(Qar.table_stride r0)key 32 ->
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
set(r1:=QlT.relocated_row r0 heap nodes order).
pose proof Grown as((_ & _ & _ & (_ & _ & _ & _ & _ & pos' & nx & lv & sl & Lay' & _)) & _).
unfold r1,QlT.relocated_row in Lay';cbn[table_arrays_at array_keys array_nodes array_order table_address]in Lay'.
pose proof Lay' as((_ & NR & _) & _ & KN & _).
assert(Segs:forall c k,instance_segments r1 c k ->instance_segments r0 c k \/w2n heap<=w2n c).
{ intros c k Seg;unfold instance_segments,array_segments,table_segment,r1,QlT.relocated_row in Seg;cbn[table_arrays_at array_keys array_nodes array_order table_address]in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;split;reflexivity|right;lia|right;lia|right;lia]. }
exists stop,r1;split;[exact Segs|];split;[exact Grows|split;[reflexivity|split;[|exact Reg']]].
apply(xgroup_table_step X s0 s t heap stop rows R rec0 r0 r1 G H0 Grows Dom Be Frame);[|reflexivity|exact Segs].
split;[exact B32|split;[exact Grown|split;[|rewrite <-B32;exact Out]]].
intros b n c k Rb Seg;destruct(Segs c k Seg)as[S0|High];[exact(Apart b n c k Rb S0)|].
destruct(Below b n Rb)as(_ & _ & B3);left;lia.
Qed.
End Qdhy.

Module Qdhz.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QIk Qg4 QdT QaP QlT Qoy.



Import Q0p.
Import QlV Q5U Qjz Qcyj QkB.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdhy.
Theorem storage_miss_region_origin {F} X(s0 s u:state 64 F) rows rec0 r heap R out key:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qar.table_stride r)key 32 ->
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
End Qdhz.

Module QdhA.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qcbz Qnt.
Import Qaeh Qeg.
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
End QdhA.

Module QcQB.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QIk Qg4 QdT QaP QlT Qoy.



Import Q0p.
Import QlV Q5U Qjz Qcyj QkB.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdhz QdhA Qaeh.
Theorem storage_lookup_region_origin {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx nv ret:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
resident_table_query tab heap(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(Qar.table_stride r)key 32 ->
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
unfold write_choice in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QRv.loc]in Choice.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
-  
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
-  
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
End QcQB.

Module QdhB.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Import QlV.

Import QZt QajW Qald QDo.
Import QvF.

Import Base.
Import Qi9 QhC Qof QDD QH4 QMh QMs QJi QcN Qey QalY QaY.
Import Qcp QJA QLP QLj QNa QOA Qajk QJq QHK Qkk Qf8.
Import QeX QdL Qax Qaar Qan QbY QzK QGV Qa0 Qbm.
Import Qal1 QvF QlV Q2p.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qamv Qab Qqo QRs Qd0 Qtw QbK Qbo ProtectedGlobal.
Import QdV Q5w Qao Qcz Q92.
Import Qabr QUH Q4q Q9Q QmA QajE Q1r QakJ Qbp.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qcbz Qnt.
Import QlN Qaah QcQB Qaeh.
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
End QdhB.

Module Qbbh.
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
Import QRv QlV Qnt QU QO5 QQ Qab Qcz Qac QN QT QJ Qaf Qaa QbI Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QayX QiB Qt3 QfI Qcw Qby QG Qey.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QRv.loc "ad";Const(n2w 0)]))write_lookup).
Import Qaah QaU Qaeh QlN QIk Qar.
Import QcQA.
Import QcQB.
Import QdhB.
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
cbn[ProofBatch0071.QRv.loc eval extra.OPT_MMAP]in Read;rewrite Ad in Read;cbn in Read.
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
End Qbbh.

Module QaLX.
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
Import QRv QlV Qnt QU QO5 QQ Qab Qcz Qac QN QT QJ Qaf Qaa QbI Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QayX QiB Qt3 QfI Qcw Qby QG Qey.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QRv.loc "ad";Const(n2w 0)]))write_lookup).
Import QavR Qa6Y QaGX QhT Qtj Qde Qtw QaG QlN Qar Qah.
Import Qayb Qa75.
Import Qa9u Qse.
Import Qbbg Qbbh QaEm QIk.
Theorem storage_add_returns_private_group {F} X(initial s0 s t:state 64 F)hp rows R out acc key slot idx nv ret parts records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial add_body s ->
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
End QaLX.

Module Qui.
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
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QRv.loc "ad";Const(n2w 0)]))write_lookup).
Local Definition add_names:=Eval vm_compute in grow_preparation 18 [strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qah.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member add_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbbe Qde QavR QfI Qnt.
Import Qbbf Qse Qhz.
Import QaLW QaLX.
Definition storage_scan_ownership {F} X (s:state 64 F) dir out hp (parts:word 64->N->Prop) records zones :=
exists origin registry regions,xgroup_inv X origin s hp registry regions out /\ accounts_inv s hp dir registry regions X /\private_storage_apart registry regions records zones.
End Qui.

Module QYa.
Import Base Classical.
Import words.
Import panSem.
Import Qt3 Qj4 QkQ Qb9 QaD QcF QcV QY Qb2.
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
End QYa.

Module Qzz.
Import Base Classical.
Import words.
Import panSem.
Import QkV Qtj Qfq QY Qae Qcw Qam QYa.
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
End Qzz.

Module Qat9.
Import Base Classical.
Import words.
Import panSem.
Import Qzz QdI Qhz Qui Qcw QaH Qng Qdq Qds Qtj QnZ QdK QiJ Qse Qam QGA Qad QY Qae.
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
End Qat9.

Module Qa5x.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo Qacw.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qfn Qdb.
Import QbLY Qcll QYv.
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
End Qa5x.

Module Qa60.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qdb.
Import Qa39 Qq5 QCE QQ9 Qac Qacw.
Import Qa5x.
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
End Qa60.

Module QaDO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhw QlV Qnt QlN QIk QO5 Qh1 QagG Qad Qg7 Qei Qae Qam QaG Qar Qtj Qse Qui QY QU.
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
End QaDO.

Module Qa9w.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qdb.
Import Qa39 Qq5 QCE QQ9 Qac Qacw.
Import Qa5x.
Import Qa60 QHo QaDO Qui Qse QlN Qnt.
Import QlV QIk Qar QYv QaG Qa4a.
Import QYa QvF Qei QkQ.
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
End Qa9w.

Module Qa9x.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qdb.
Import Qa39 Qq5 QCE QQ9 Qac Qacw.
Import Qa5x.
Import Qa60 QHo QaDO Qui Qse QlN Qnt.
Import QlV QIk Qar QYv QaG Qa4a.
Import Qa9w QfI Qva Qde Qri Qb2.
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
pose proof(Qva.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold contained_word in Cell;lia.
+ intros p size Zone;pose proof(account_table_apart_catalog_zone s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold contained_word in Cell;unfold segment_apart in *;lia.
- intros b len P;destruct(proj1(proj2(proj1 Group))b len P)as(L & W & End & Diff & Sep);split;[exact L|split;[exact W|split;[lia|exact(conj Diff Sep)]]].
- destruct AT as[(_ & _ & _ & _ & _ & _ & _ & _ & Sep)|(p & next & Sep & _)];exact Sep.
Qed.
End Qa9x.

Module Qa9y.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo Qacw.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qfn Qdb.
Import QbLY Qcll QYv.
Import Qad2 QcPY Q9F.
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
End Qa9y.

Module Qbbi.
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
Import QRv QlV Qnt QU QO5 QQ Qab Qcz Qac QN QT QJ Qaf Qaa QbI Qam Qae Qad Qbc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QayX QiB Qt3 QfI Qcw Qby QG Qey.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QRv.loc "ad";Const(n2w 0)]))write_lookup).
Import Qar QY QaEl QaCt.
Import Qa9v QaEm Qse.
Import Qui.
Import Qa6Z.
Theorem ensure_account_storage_ownership {F} X(initial s t:state 64 F)hp out acc key ptr segments records zones:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial (function_body guestFn_bal_ensure_account) s ->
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
End Qbbi.

Module Qa0l.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qva QaQF Qt3 QaPP QG QbI Qam.
Import Qab QaTC QaTD.
Import Qad0 QaXz QkV QaVu Qacw Qkv.
Import Qcw QaXA Q9m Qa1D.
Import Qa37.
Import QayX QiB Qey Qcy Qba.
Import QfI.
Lemma bound_account_scalar {F}(s t mid:state 64 F) q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qbbi Qui QlV QIk Qnt Qar.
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
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
storage_scan_ownership X s tab out hp segments records zones ->catalog_directory s hp tab segments records zones ->
has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached QG.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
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
End Qa0l.

Module Qa9z.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbW QdT QaP Qho.
Import Qg4 Q9F Q1T.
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
End Qa9z.

Module Qa2U.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo Qacw.
Import QiB QaTF Qab QbI Qcy Qdb Qci Qey.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import QfI.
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
Import Qa9x Qa9y Qa0l Qa9z Qui QlV Qg4.
Theorem storage_account_row_function {F}kind k(start s t:state 64 F) hp tab segments records zones key idx rv X out:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body(row_function kind))s ->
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
End Qa2U.

Module Qbbj.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo Qacw.
Import QiB QaTF Qab QbI Qcy Qdb Qci Qey.
Import Qba Q1T QaL.
Import QfI.
Import Qa9x Qa9y Qa0l Qa9z Qui QlV Qg4.
Theorem storage_nonce_function {F}(start s t:state 64 F) hp tab segments records zones key idx val rv X out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_add_nonce_change)s ->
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
End Qbbj.

Module Qbbk.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qdb.
Import Qa39 Qq5 QCE QQ9 Qac Qacw.
Import Qa5x.
Import Qa60 QHo QaDO Qui Qse QlN Qnt.
Import QlV QIk Qar QYv QaG Qa4a.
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
End Qbbk.

Module Qbbl.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo.
Import QaTF Qab QbI Qcy Qci Qey.
Import QiB QR7 QaTE Q1i Qaq Qbx Qau Qaa Ql1 Qdb.
Import Qa39 Qq5 QCE QQ9 Qac Qacw.
Import Qa5x.
Import Qa60 QHo QaDO Qui Qse QlN Qnt.
Import QlV QIk Qar QYv QaG Qa4a.
Import Qbbk Qa9w.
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
End Qbbl.

Module QaBx.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qof QDD Qat QQ Qad Qae Qfo Qa9 QlJ QZ Qau QaB.
Import QH4 QaA.
Import QMh.
Import QMs QaG Qfq.
Import Qo9 Qtf.
Import QKI Qo4 Qf3.
Import Qzj QaC Qaj QY.
Import Qqw QJi QJ Qbx Qac.
Import alignment.
Import Parameters.
Import Qga QaJ Qbw Qb9 QaD Qfo QZ.
Import QLP QcN.
Import QLj QJA QNa.

Import Q5x Qq5.
Import Qjb Qtw QOA Qaa Qqo Qd0 Qah.
Local Opaque guestAst.
Import Qt3 QJA QJi Qam.
Import Qva QRs.
Import Qln QUa Q1T.
Import QkV Qtj.
Import QabJ QUz.
Import Qcw.
Import Q9m QZX.
Import Qad1 Q9F Qad2.
Import QafZ Qafs QaeU Qaf0.
Import Qage QagD QagE QagF Qtw Qd0 Qah.
Import Qaf1 Qad0 QafJ Qqo Qacw.
Import QiB QaTF Qab QbI Qcy Qdb Qci Qey.
Import Qa4a Qa9m Qa9n QfI Qajq Qaf QbB QabK Qa38.
Import Qa2U Qbbj Qbbl Qui QlV.
Theorem storage_vector_function {F}(start before s t:state 64 F) cmd hp tab segments records zones rv X out:
List.In cmd vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call before ->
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
End QaBx.

Module QcQC.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum Qu6 QaS Qa2 QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaJ Qbe Qbh QaQ QasT.
Theorem account_vector_retains_transaction_row {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
End QcQC.

Module QaAI.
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
End QaAI.

Module Qatv.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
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
End Qatv.

Module QakZ.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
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
End QakZ.

Module Qaun.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhw QlV Qnt QlN QIk QO5 Qh1 QagG Qad Qg7 Qei Qae Qam QaG Qar Qtj Qse Qui QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaDO QawA Qde QhT Qcw QaH QQ Qat9 QdI Qhz.
Definition storage_index_private_reads {F}(s:state 64 F)hp dir rows R ks ns ord half parts records zones b len:=
index_owns rows R(fun _ _=>False)dir ks ns ord half b len \/directory_read_piece s hp dir parts records zones b len.
End Qaun.

Module QauV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhw QlV Qnt QlN QIk QO5 Qh1 QagG Qad Qg7 Qei Qae Qam QaG Qar Qtj Qse Qui QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaDO QawA Qde QhT Qcw QaH QQ Qat9 QdI Qhz.
Import Qaun QHo Qb2.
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
pose proof(Qva.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Seg)as Fit.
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
End QauV.

Module QaxI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhw QlV Qnt QlN QIk QO5 Qh1 QagG Qad Qg7 Qei Qae Qam QaG Qar Qtj Qse Qui QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaDO QawA Qde QhT Qcw QaH QQ Qat9 QdI Qhz.
Import Qaun QHo Qb2.
Import Qds Qv4.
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
End QaxI.

Module QaEn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhw QlV Qnt QlN QIk QO5 Qh1 QagG Qad Qg7 Qei Qae Qam QaG Qar Qtj Qse Qui QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaDO QawA Qde QhT Qcw QaH QQ Qat9 QdI Qhz.
Import Qaun QHo Qb2.
Import QauV.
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
End QaEn.

Module QdhC.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import QbWS QbL QbV QaeB QaX.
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
End QdhC.

Module QaJq.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV QaxI Qaun Qhz Qui QlN Qnt QlV Qds.
Import QaEn.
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
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qfy.active_key_region) S)as Ap.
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
End QaJq.

Module QZh.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV QaxI Qaun Qhz Qui QlN Qnt QlV Qds.
Import QaEn.
Import QcF QdhC QbL QOG QaX QbV QaJq.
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
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qfy.active_key_region) S)as Ap.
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
{ intros a (j & J & ->);change(table_bytes r=52)in W;rewrite W in J;exists key,64;split;[apply Qfy.active_key_region|].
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
End QZh.

Module Q1b.
Import Base Classical.
Import words.
Import panSem.
Import Q5g QdI Qhz Qui Qad QaG Qam QBp QaH Qbh Qeh QaX Qar QbL.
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
End Q1b.

Module Qadt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem.
Import Q5g QaIJ QaTH Q1b Qui Qhz QdI Qcw Qds Qse QaG Qam QvF QHo Qv4 QlN Qhw Qt3 Qad QIk Qar Qbw QkV Qae QlV Qaeh.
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
End Qadt.

Module QXf.
Import Base Classical.
Import words.
Import panSem.
Import Qadt Q1b Q5g QdI Qhz Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaX Qar QaD Qdt QY QU Qae Qt3 QkV Qv4.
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
Import Qa3 Qbd Qby QbV.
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
End QXf.

Module Qap1.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum Qu6 QaS Qa2 QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaJ Qbe Qbh QaQ QasT.
Import Qjm Qeh QkB QcQC Qaz.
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
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
Import QZh QaJq QXf Qfy Qbn Qa6.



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
End Qap1.

Module Qbwp.
Import Base Classical.
Import words.
Import panSem.
Import Qaw Qa3 Qbd QaS Qa2 QaH QkL.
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
End Qbwp.

Module Qcyk.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qbwp.
Theorem registered_allocation_runtime_with_words {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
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
End Qcyk.

Module Qb3n.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qah.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qah.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qcyk.
Theorem registered_allocation_runtime {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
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
End Qb3n.

Module Qa0m.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaFq Qcw QhT QnZ QgF Qan2 Qb3n QOG QiJ Qde QGA Qjm Qva QfI Qeh Qds QgZ Qajp.
Theorem registered_account_index_allocation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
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
End Qa0m.

Module Qa76.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Theorem registered_index_allocation_fields {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(index_record_alloc false)s ->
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
End Qa76.

Module QaLY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhw QlV Qnt QlN QIk QO5 Qh1 QagG Qad Qg7 Qei Qae Qam QaG Qar Qtj Qse Qui QY QU.
Import Parameters SourceSemantics.
Open Scope N_scope.

Import QaDO QawA Qde QhT Qcw QaH QQ Qat9 QdI Qhz.
Import Qaun QHo Qb2.
Import Qds Qv4.
Import QauV Qdq.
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
End QaLY.

Module QaKB.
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
Import QaAI Q0M Qng Qdu QqD QT2 Qax8 Qfy QD1.
Import QVH Qbd QbU ProtectedGlobal QcD.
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
End QaKB.

Module QaO1.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaBv Q9n Qjm.
Import QaKB QVH ProtectedGlobal QbRf.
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
End QaO1.

Module QU8.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaKB QVH QaO1 QT2 ProtectedGlobal Qaw Qbh QbL Qa3 Qbd Qbe QaJ.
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
End QU8.

Module QJ6.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaKB QVH QaO1 QT2 ProtectedGlobal Qaw Qbh Qa3 Qbd Qbe QaJ.
Import QU8 QbL QbV.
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
End QJ6.

Module QaES.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum Qu6 QaS Qa2 QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaJ Qbe Qbh QaQ QasT.
Import QJ6 QU8 QdE.
Import ListNotations.
Theorem account_vector_retains_index_coverage {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
End QaES.

Module QNE.
Import Qaw.
Import QkL.
Import Base Classical.
Import words.
Import panSem.
Import Qadt Q1b Q5g QdI Qhz Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaX Qar QaD Qdt QY QU Qae Qt3 QkV Qv4.
Open Scope N_scope.

Import QXf QnZ QdK QiJ Qds QbV Qbd Qye Qdh.
Import QIl Qcr Qb8 Qa3 Qdn.
Import Qaj QJ6 QZ Qbj.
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
End QNE.

Module Qavv.
Import Qb8.
Import panLang.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaKB QVH QaO1 QT2 ProtectedGlobal Qaw Qbh Qa3 Qbd Qbe QaJ.
Import QU8 QbL QbV.
Import QJ6 Qid.
Import QNE Qye Qap1 Qdh.
Import Qj3 QNN.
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
End Qavv.

Module QaGw.
Import QkL.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum Qu6 QaS Qa2 QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaJ Qbe Qbh QaQ QasT.
Import QalL Qye QcP9 Qdh.
Import ListNotations.
Theorem account_vector_retains_lookup_coverage {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
End QaGw.

Module QpS.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Definition account_scan_workspace {F}(s:state 64 F)(bs tx buf arr msg:word 64) owns X :=
protected_account_read_mark s bs tx X /\ X buf 64 /\ X (n2w 88)(w2n arr+128-88) /\ account_index_tables_covered s bs X /\ covers_runtime_lookup s bs tx msg owns X.
Lemma account_workspace_frame {F}(s t:state 64 F)bs tx buf arr msg owns X:
state_frame t=state_frame s ->account_scan_workspace s bs tx buf arr msg owns X ->account_scan_workspace t bs tx buf arr msg owns X.
Proof. intros E (Mk & Buf & P & C & Look);exact(conj(protected_account_read_mark_frame s t bs tx X E Mk)(conj Buf(conj P(conj(account_index_covered_frame s t bs X E C)(lookup_coverage_same_frame s t bs tx msg owns X E Look))))). Qed.
End QpS.

Module QaFu.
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
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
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
End QaFu.

Module QaNo.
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
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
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
End QaNo.

Module QclQ.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qbh Qbe Qan2 Qrx QG QQe QZ Qac Qab.
Import Qdh QkL Qep Qah QIl.
Local Abbreviation allocation:=(index_record_alloc false).
Import QaBv Q9n Qjm.
Import Qabu QaBw QIA QkB.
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
End QclQ.

Module QbDo.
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
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QclQ Qep Q1U.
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
End QbDo.

Module QbzK.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qep QbRf.
Import QQe Qbh QbL QaJ QU QY QZ Qbw Qbe.
Theorem account_witness_scan_fields input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QbzK.

Module QbDp.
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
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import Qcby QQe.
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
End QbDp.

Module Qbgx.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV Qby QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qacz QauV Qhz Qui QlN Qcw QaLY Qdq QaxI Qaun QlV Qnt.
Theorem account_witness_registered_storage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) out prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Qbgx.

Module QbWV.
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

Import QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn.
Import Qvq QVt QbI QcT.
Local Abbreviation setter := (function_body guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key union_member)(functions guestAst) &&
keeps_key key union_member setter)[strlit "bs";strlit "ts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QZh.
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
End QbWV.

Module Qb3o.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QbWV QIA Qaje Qa3 Qvq QkB.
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
End Qb3o.

Module QcbA.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QbWV Qaje Qa3 Qvq QkB.
Import Qb3o Qj3.
Import QbL QiI QIA QaFq.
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
End QcbA.

Module QbMh.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qacz QauV Qhz Qui QlN Qcw QaLY Qdq QaxI Qaun QlV Qnt.
Import QbL Qbh QbV Qbj Qby.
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
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QbMh.

Module QcbB.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QiI.
Import QgF Qvm.
Import Qael QdI Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qacz QauV Qhz Qui QlN Qcw QaLY Qdq QaxI Qaun QlV Qnt.
Import QbL Qbh QbV Qbj Qby.
Import QbMh Qbe QaJ QaQ Qa3.
Theorem account_witness_keeps_block_index input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End QcbB.

Module Qar8.
Import Qaw.
Import QkL.
Import Base Classical.
Import words.
Import panSem.
Import Qadt Q1b Q5g QdI Qhz Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaX Qar QaD Qdt QY QU Qae Qt3 QkV Qv4.
Open Scope N_scope.

Import QXf QnZ QdK QiJ Qds QbV Qbd Qye Qdh.
Import QIl Qcr Qb8 Qa3 Qdn.
Import QalL.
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
End Qar8.

Module Qa4d.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QiI.
Import QgF Qvm.
Import Qael QdI Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qacz QauV Qhz Qui QlN Qcw QaLY Qdq QaxI Qaun QlV Qnt.
Import QbL Qbh QbV Qbj Qby.
Import QbMh Qbe QaJ QaQ Qa3.
Import Qar8 Qye QaKB QVH QcD.
Theorem account_witness_keeps_lookup_coverage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Qa4d.

Module QUA.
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
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import Qep Q1U QbDo QaFu QaWp QNN Qhy.
Import QbzK QbDp QQe.
Import Qbgx Qui Qhz Qar Qam Qad.
Import QcbA QbMh QcbB Qby.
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
Import Qavv Qa4d Qye.
End QUA.

Module Qa9A.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Q5g QXf Q1b Qadt QdE Qar QvF Qnt QlN QaIJ QaTH QawA QkV Qam QaX QbV QaH Qh1 Qby Qbh Qad Qae.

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
End Qa9A.

Module QFL.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qa9A Qar Qby QbV QbL Qae.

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
End QFL.

Module QbiC.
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

Import Qbh Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QIl Qdh.
Import Qjm.
Import QQo QbE QnZ QdI QcF Qeh Qds Qa2 Qng QarJ QPe QOB.
Import QBp QgZ QYw.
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
End QbiC.

Module QbiD.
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

Import Qbh Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QIl Qdh.
Import Qjm.
Import QQo QbE QnZ QdI Qeh Qds Qa2 Qng QarJ QPe QOB.
Import QbiC Qe8 QcF Qe9 Qt3 Qaf1 Qaqw Qcw Qr2.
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
End QbiD.

Module Qyq.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QasT Qar Qbj QaX.
Definition catalog_instance {F}(s:state 64 F) hp parts records zones ix :=
instance_ready s hp ix /\ forall b len,instance_segments ix b len -> catalog_protected_region parts records zones b len.
Theorem vector_preserves_catalog_instance {F}(start en b u z:state 64 F)hp dir parts records zones f (vs:list(panSem.v 64)) cmd ls rt rv ix:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
End Qyq.

Module QdhD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Q5g QXf Q1b Qadt QdE Qar QvF Qnt QlN QaIJ QaTH QawA QkV Qam QaX QbV QaH Qh1 Qby Qbh Qad Qae.

Open Scope N_scope.
Import QbiD Qb9 Qcw Qds Qyq QHo Qv4 Qei QY Qa9A QUz QU Qtj Qat.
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
End QdhD.

Module Qu7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Q5g QXf Q1b Qadt QdE Qar QvF Qnt QlN QaIJ QaTH QawA QkV Qam QaX QbV QaH Qh1 Qby Qbh Qad Qae.

Open Scope N_scope.
Import QbiD Qb9 Qcw Qds Qyq QHo Qv4 Qei QY Qa9A QUz QU Qtj Qat.
Import QdhD Qhz QdI QnZ Qdq.
Import Qui Qse.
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
End Qu7.

Module QaAJ.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QauR Qfi Qa0 QaR Qbi Qh5 Qas Qbk Qco Qbn Qaw QpB Qby QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qarf QgZ Qr2 QaQ QjV Qad.
Import Qbh QiB QYw QaH Qar Qacg Qby.
Import QdI QnZ QfI Qhg.
Import Qui Qhz QlV Qnt.
Import QdE Qu7 Qyq.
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
End QaAJ.

Module Qtp.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qar Qby QbV QbL Qac.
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
End Qtp.

Module Qcyl.
Import Base.
Import words.
Import panSem.
Import Qcw QlN QvF Qt3 Qzz QYa QHo Qv4 Qtj QkV Qad.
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
End Qcyl.

Module Qa9B.
Import Base Classical.
Import words.
Import panSem.
Import Qzz QdI Qhz Qui Qcw QaH Qng Qdq Qds Qtj QnZ QdK QiJ Qse Qam QGA Qad QY Qae.
Open Scope N_scope.

Import finite_map.
Import Qcyl Qu7 Qyq Qby Qar.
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
End Qa9B.

Module QbsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarG QG9 Qbe Qbw QaS Qa2 Qar Qbj QaX QZ Qam QsM QaJ.
Open Scope N_scope.
Import Parameters.
Import Qas.
Import QdE Qd3 QaH Qby Qbd QiI Qeh Qjm QcU.
Import QbpQ.
Import Qad QaBv QaG.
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
End QbsL.

Module Qa2V.
Import Qtp.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QbWV QIA Qaje Qa3 Qvq QkB.
Import Qb3o QFL Qu7 Qa9B QbsL QbE QasS QhT.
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
End Qa2V.

Module QaFv.
Import Qtp.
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
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.
Import QkB Qjm Qg4 Qei Qo9 Q0M.
Import SourceSemantics Parameters.
Import QaD Qae QcV Qah Qtw.
Import Qatv QakZ QauV Qaun QlN Qnt QlV Qds.

Import QZh Qan2 Qa0m Qa76 Qrx Qep QdE QaFq QaG QaLY Qt3 Qas QZ QbV Qcw QaxI Qse Qby QaEn Qhz Qui.
Local Abbreviation allocation:=(index_record_alloc false).
Import QbWV QIA Qaje Qa3 Qvq QkB.
Import Qb3o Qj3.
Import Qa2V QFL Qu7 QaAJ QbE.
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
End QaFv.

Module Qcym.
Import Qtp.
Import Qas.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QBZ QbV QiI.
Import QgF Qvm.
Import Qael QdI QaQ Qaw QaH Qas Qbn QnV Qn3 QnZ.
Import Qacz QauV Qhz Qui QlN Qcw QaLY Qdq QaxI Qaun QlV Qnt.
Import Qbgx QFL Qa9B Qu7 QbE QasS Qby QhT QaX.
Theorem account_witness_indexed_scan input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Qcym.

Module Qbnw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q08 QbX Qb4 Qd1 QG Qc4 Qb0 Qa5 QcR Q5f Qnv Qm1 QDp Qcb Qou Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkm QakR QaaY QqI.
Import Qev Qbd Qd3 QeI Qae Qad.
Theorem initialized_first_slab_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first bs pl rows n bo arr lo buf hp,reached QG.entry_call start beacon_call_site b /\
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
End Qbnw.

Module QbDq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q08 QbX Qb4 Qd1 QG Qc4 Qb0 Qa5 QcR Q5f Qnv Qm1 QDp Qcb Qou Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkm QakR QaaY QqI.
Import Qev Qbd Qd3 QeI Qae Qad.
Import QbB QA0 QAQ QAD QbZ Qbnw.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QBk Qch QcZ.
Definition system_message_requirements {F}(start first:state 64 F)lower lo buf:=
slab_callee_ok sys_body first first lo buf(strlit "process_message_call") \/
(exists previous,lower=previous+1 /\msg_slab_sites start first lower lo buf).
Theorem first_system_incorporation_slab input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first lo buf,reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b sys_body first /\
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
End QbDq.

Module QclR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv Qd8 Qda Qbi Qat Qot Qae QjM.
Import alignment.

Import QbB Qf2 Qcf QgR Qck Qcd QcK Qju QbR QdT QaP.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start system_incorporate_then_mark s ->lower<=clock s ->guest_arenas s.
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
End QclR.

Module QxV.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q08 QbX Qb4 Qd1 QG Qc4 Qb0 Qa5 QcR Q5f Qnv Qm1 QDp Qcb Qou Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkm QakR QaaY QqI.
Import Qev Qbd Qd3 QeI Qae Qad.
Import QbB QA0 QAQ QAD QbZ Qbnw.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbDq QclR Q5g Qw5 QcB QaY QbB Qay QaP QdE.
Import QXx QcF QaD QZ.
Import QbL QaYZ QbsL QaX QbV Qar Qby Qam.
Definition named_builder_indices_apart {F}(s:state 64 F):=forall hp ac st,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ac)) ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp ac ->instance_ready s hp st ->builder_indices_apart ac st.
Example system_account_index_name:
forallb(Qah.entry_ok(builder_index_name false)Qd0.after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)Qd0.after_builder_name sys_body=true.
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
End QxV.

Module QHx.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QxV Qa2V Qtp QUA QU8 QbsL Qar Qby Qad QbE QY Qam.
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
End QHx.

Module Qay1.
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
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import Qep Q1U QbDo QaFu QaWp QNN Qhy.
Import QbzK QbDp QQe.
Import Qbgx Qui Qhz Qar Qam Qad.
Import QcbA QbMh QcbB Qby.
Import Qavv Qa4d Qye QUA QFL Qu7 QaAJ QaFv Qcym QHx Qtp QbE Qa2V QxV.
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
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Qay1.

Module QaUG.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Example vector_storage_index_closed:forallb(Qah.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_vector_keeps_indexed_storage_registration {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
End QaUG.

Module QaRA.
Import Qtp.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Import QaUG QFL QbE.
Theorem account_vector_storage_index_span {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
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
End QaRA.

Module QvG.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS Qay1 QFL Qu7 QaAJ QaFv QHx Qtp QbE QaRA QaUG.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b len,instance_segments st b len ->X b len.
Lemma named_storage_coverage_origin {F}(s t:state 64 F)(X Y:word 64->N->Prop):
storage_index_origin s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h & P & G & Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qa9A QXf.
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
End QvG.

Module QbWW.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import QU Qab Qaa Qaf QN.
Import finite_map.
Import QaH Qbh Qac Qam Qdh Qye QaQ Qh1 Qar Qbe QbV QbL Qbd QaJ Qa3 Qad QY QaD Qby QauE QJ QQ QG Qrx Qae QaX QaG.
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
mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached QG.entry_call initial(index_record_alloc true)s ->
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
End QbWW.

Module QdhE.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Import QZh QaX.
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
End QdhE.

Module Qbnx.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Import QZh QaX.
Import QdhE Q2o.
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
End Qbnx.

Module QbeI.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Import QaX.
Import Qd0 Qh1 Qb8 Qbnx Q2o QZh Qah Qtw QaJo.
Definition storage_peer_region {F}(s:state 64 F)bs tx msg b len:Prop:=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/
exists p, b=table_address p /\len=88 /\gas_cell s bs 72<>Word b /\
((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:
forallb(Qah.entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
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
End QbeI.

Module QclS.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Import QaX.
Import Qd0 Qh1 Qb8 Qbnx Q2o QZh Qah Qtw QaJo.
Import QbeI QUA QbE.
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
End QclS.

Module QclT.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QbWW QclS QHx QxV QbsL Qa2V QUA QbE QaH QbL QbV Qar QY Qad Qby Qae QaX Qam.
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
End QclT.

Module Qth.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Import QvG Qtp QHx Qay1 QclT Qu7 QaAJ QbE Qh1.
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
End Qth.

Module Qtd.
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
Import Qae.
Import QbV.
Import Qh1.
Import Qam.
Import QaJ.
Import Qac.
Import Qby.
Import QaH.
Import Qad.
Import Qth QIl QNE QbL Qjm Qdh Qye QpS QJ6 Qu7 Qhz QgZ QiI Qa2 QaS Qa3 Qar QY QZ QaD.

 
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
 
assert(Eix:ix=st).
{ apply(unchanged_row_header_identity u v hu hp' st ix(fresh_instance_is_reusable u hu st Rst)(fresh_instance_is_reusable v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C). }
subst ix.
 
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
End Qtd.

Module Qa9C.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qar7 Qtd QbV QbL Qar Qa2 QaS Qa3 QaH Qae Qby Qad QbU Qbd.

 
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
End Qa9C.

Module QaC5.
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
Import Qae.
Import QbV.
Import Qh1.
Import Qam.
Import QaJ.
Import Qac.
Import Qby.
Import QaH.
Import Qad.
Import Qth QIl QNE QbL Qjm Qdh Qye QpS QJ6 Qu7 Qhz QgZ QiI Qa2 QaS Qa3 Qar QY QaD.

Import Qbh Qtd QaQ Qr2 Qa9C QavQ QaoR Qas QbE QaX QZ.

 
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

Import QuV.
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
End QaC5.

Module Qcyn.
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
Import QeH Qjn Qee QbM Qff QaF QaN.
Import Qiv.
Import Qas Qlp QpR QaQ Qr2 Qam Qbd Qby.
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
End Qcyn.

Module QaoS.
Import QcQy.
Import QjH QEf QavP QaVw QaE.
Import Parameters.
Import Qur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import QgU QrH QDw QBT Qmz Qbf QU QY Qco Qaw Qas Qby Qad Qah Qac QN QJ Qaf QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbeH QaO0 QavQ Qab Qer QPZ Qw5 Qd0 Qah QDw QrH QaT Qbf QaR.
Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qer QBT QY.
Import Qa74 Qgo QkC QZ QqE.
Import QaC5 QaQ Qcyn Qcyf.
 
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
+ assert(Frame:forall ep,evaluate(QgU.epilogue_call,x)=(None,ep) ->state_frame ep=state_frame x).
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
End QaoS.

Module Q5i.
Import QaQ.
Import Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qco Qas QaK Qai Qaa Qac QaR QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qb0 QaK.
Import QbX QbG Qaw Qad QSY.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb28 Qfe Qbn QaoS Qbd.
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
reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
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
End Q5i.

Module QdhF.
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
Import QT QN Qad Qae QbT QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaCW QaW Qa1.
Import list.
Import QaN2 QJ Qah Qij Qax Qju Qcd Qcv Qm8 QcC QaP QbR Qc2 Qan Qao ProtectedGlobal QbK QaL Qau.
Import extra.
Import Parameters.
Import QhX Qis Qkt QbW Qay QpY Qbc QG Qa1 Qk2 Qao.
Import QAK.
Import QMy Qac.
Import Q09 Qmo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qmo Qcu Qn8 Qnl QaP Qho ProtectedGlobal QdT Qtz.
Import Qab Qaa Qby6 QaXe QqV Qcd QgY QbT QaCW Qav QhN Qeo.
Import Qnv QbkA QbLL Qcc Qap QaW.
Import alignment.
Import Qhc QhX.
Import Q8l QbkA.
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
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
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
reached QG.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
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

Import Qbpz Qm0 QeA Qah.
Theorem system_target_key_order {F}(start s:state 64 F) key cell:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)s ->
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
End QdhF.

Module QbWX.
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
Import QbW Qju QpY QT Qah Qav QMy Qax QaV Qak Qcd Qbb Q8l Qbr Qbc Qa1 QbT QcG QQ Qab Qaf Qan QJ QeD QaP QbJ Qbm Qaa Q09 QhX QN QG Qis QdW QcA Qad Qao Qau Qay Qa7Z.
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
mapped start ->base_addr start=n2w sourceBase ->decoder_call_mark p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(input_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(input_key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End QbWX.

Module Qzm.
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
Import Qfr QaA QaIu QbWX QBm QaAb Qb0 Qci QbG Qb3 QY QT Qah QU QaWe Qa0b QaXp QbH Qav QMy Qap QZ Qak QaWk QaO Qbb Qa2T Qbia Qa5h QbzD QaVo Q8l Qbr Qbc QajD Qaly Qa6L QcJ Qbge QbT Qa0 Qbq Qk2 Qa6K Qa5i QQ Qab Qai Qdb QabL QaZ Qaf QaPJ Qaqr QJ QaP QaXr QhX QN Qbsj Qbib QbV9 Qbic Qbm8 QbpB QbpC QjX QG Qad QasP QfK Qau Q00 Qay Qae.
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
reached QG.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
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
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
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
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl (fin bs:word 64),installed_key_before start si /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\allocated_through(w2n fin)(globals u) /\allocated_withdrawal_slice(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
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
reached QG.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached QG.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_key_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start validation_site s ->has_word s(strlit "si")si ->installed_key_before start si.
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
reached QG.entry_call start execute_suffix t ->has_word t(strlit "si")si ->installed_key_before start si.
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\installed_key_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _).
destruct(ProofBatch0075.Qa2T.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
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
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\installed_key_before start pl.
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
End Qzm.

Module QaY1.
Import QT Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf Qad QJ Qac QN QG QQ Qak Qah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qm0 Qbpz Qnv QcB QMy Q8l Q09 QcOH QcW QcJ QhR Qr6 Qaya Qazy QdhF Qzm QjX Qav.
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
reached QG.entry_call start body sys ->reached body sys p head ->
(driver_workspace_order head a <->digit_workspace_before start a /\installed_key_before start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & _ & _ & Init & Ksys & _).
destruct(reached_digit_workspace start sys fresh_marker QcB.fresh_tx_call M Base (declared_workspace_zero _ _ D) fresh_observed eq_refl Fresh)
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
reached QG.entry_call start body sys ->reached body sys p head ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
driver_workspace_order head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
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
End QaY1.

Module QaGx.
Import QaY1.
Import Qam.
Import QaQ.
Import Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qco Qas QaK Qai Qaa Qac QaR QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qb0 QaK.
Import QbX QbG Qaw Qad QSY.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb28 Qfe Qbn QaoS Qbd.
Import Qcc Qap Q5i.

 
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
End QaGx.

Module Qa5y.
Import QaQ.
Import Qae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qco Qas QaK Qai Qaa Qac QaR QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qb0 QaK.
Import QbX QbG Qaw Qad QSY.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qb28 Qfe Qbn QaoS Qbd.
Import Q5i QaGx.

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
End Qa5y.

Module QbeJ.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Import Qco.
Import QkN Qjm QuG Qia QaH Qbh Qeh Qb5 Qg0 Qn8 ProtectedGlobal Qah.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qi4 QaQ Qlz.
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
End QbeJ.

Module Qcyo.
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
Import QdK QbN Qas Qd9 QgF QbV QbL Qar Qbj Qa2 Qdq QjS Qhh Qbd QaS Qds QiB Qcw QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 Qbe QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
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
End Qcyo.

Module Qcyp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QU QhT Qde Qi4 Qia QaH Qby QiJ Qcw QjV QiI QaX Qad Qam Qar Qbj QQ QN QT Qaf QJ ProtectedGlobal Qah.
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
End Qcyp.

Module QcQD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg.
Import QLn QAY QaJk.
Import QaBn QaIA QaK8 QvA QKb.
Import Qlz Qjm QaJX QH1 QuP QkN.
Import Qb2 QkS Qia QuG Qg8 QyU Qfv.

 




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
End QcQD.

Module Qcyq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg.
Import QLn QAY QaJk.
Import QaBn QaIA QaK8 QvA QKb.
Import Qlz Qjm QaJX QH1 QuP QkN.
Import QcQD Qb2 Qd4 Q3n Qfv Qau QuV QkS Qia QY QmE QU Qah Qr7 Qps QiJ QiI.

 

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
{ change (eval s (panLang.Load One (QU.increment (strlit "child") (n2w ti)))=Some table_value) in Tv;cbn [eval] in Tv;rewrite (increment_eval s _ _ (n2w ti) Child) in Tv.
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
exact(Qah.run_keeps_key k access_allow Closed(_,e)(proj1 M)Checked _ _ Run). }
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
End Qcyq.

Module Qqy.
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
Import QN QT QaQ Qjm QIV Qqk Qa2 Qaw QaS Qa3 Qlu QZ QaD QY QaH Qar QaX QaJ Qam Qad Qae Qg7 Qhw.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma ready_segments_below {F}(s:state 64 F)hp r c k:reusable_instance_ready s hp r ->instance_segments r c k ->w2n c+k<=w2n hp.
Proof.
intros(_ & _ & Wide & (_ & _ & _ & _ & End & pos & next & live & slots & Lay & _)) Seg.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qar.table_stride in *;lia.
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




 
End Qqy.

Module QarL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QaEM Qbh QaH Qeh QaX Qar Qam Qg7 Quq Qrs QcF QY QkN.
Import QbI QkU Qjx Qjo Qib Q2m.
Import alignment.
Import QXJ QaJh QaJi QaJj QPA Qoa Qagz QavM Qax4 Qab0 QCq QJX QcV Qcg.
Import QLn QAY QaJk.
Import QaBn QaIA QaK8 QvA QKb.
Import Qlz Qjm QaJX QH1 QuP QkN.
Import Qcyq QcQD Qb2 Qd4 QuG Qia QHq Qbe Qb8 Qbn Qr2 QnZ Qep Qtk Qdh QuV QaQ QiI QiJ Qar Qam Qa2 Qaw Qas QbU Qbd Qa3 QaS QbE QaG QZ QaX QY QaD QaJ QCZ Qqy Qaq Qae.
Import Parameters.
Import Qc5 QdR.

 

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

 



 
End QarL.

Module Qcyr.
Import Qa5y QaGx QaY1 Qap.
Import QdR Qc5.
Import QbV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qaq.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QY.
Import asm.
Import QQ.
Import QbE.
Import Qad.
Import QZ.
Import QaH QaX Qar Qam QY.
Import alignment.
Import Qcyq QHq Qbe Qb8 Qtk Qdh QaQ Qar Qam Qa2 Qaw Qas QbU Qbd Qa3 QaS QbE QZ QaX QY QaJ Qaq.
Import Parameters.
Import Qc5 QdR.
 

Import QaC5 Qtd QarL QBp QkC QhT QjV Qde Qby QbL QaW.
 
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

Import Q5i Qgo QqE Qfe.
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
End Qcyr.
