From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0009 ProofBatch0019 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0001 ProofBatch0022 ProofBatch0029 ProofBatch0024 ProofBatch0008 ProofBatch0007 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0003 ProofBatch0030 ProofBatch0018 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0032 ProofBatch0031 ProofBatch0033 ProofBatch0034 ProofBatch0023 ProofBatch0028 ProofBatch0017 ProofBatch0025.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src Require combin.
From Galette.HOL.src.list.src Require list.

Module Qawv.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qk6 Qll Qai6.
Import Qawu Qml.
Import Qmu QaSo QaSp.
Import QaUr Qmm Qmp Qmr.
Import QaYF.
Import QaVf QaZ1 QaZ2 Qma.
Import QaV6 QaZ3 Qazr.
Import QdG QaCU Qaqa Qko QaG QaVg QaNb Qb1W Qk8 QmV.
Definition extension_input {F} (s:state 64 F) (node hp st pad:word64):=exists child tag len,
let frame:=saved_extension_cells(memory s)node child in
memory s node=panSem.Word(n2w 2) /\w2n node+56<=w2n hp /\memory s(node+n2w 48)%w=panSem.Word child /\memaddrs s(node+n2w 48)%w /\
memory s child=panSem.Word tag /\memory s(child+n2w 16)%w=panSem.Word len /\
(forall a,extension_cells node child a ->w2n a+8<=w2n hp) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(needs_digest child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w.
Lemma ref_width_ceiling child tag len:w2n(ref_model child tag len)<=33.
Proof.
unfold ref_model,reference_word;destruct(bool_decide(child=n2w 0));[vm_compute;discriminate|].
destruct(bool_decide(tag=n2w 0));[reflexivity|];destruct((len<+n2w 32)%w) eqn:Small;[|reflexivity].
rewrite word_lo_w2n in Small;apply N.ltb_lt in Small;change (w2n len<32) in Small;lia.
Qed.
Theorem begin_installs_extension_data {F} (s t:state 64 F) fr node hp fp sp st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord(n2w 2)) ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->extension_input s node hp st pad ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_extension_data t fr node.
Proof.
intros M P Ord StG Pg Fr Node Tag Low High (child & tag & len & Kind & Before & Ptr & Pd & ChildTag & Length & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16) Run.
destruct(initialized_compact_frontier s t fr node hp fp sp _ ret M P Ord Fr Node Tag (or_intror eq_refl) Run) as (next & Next & Adv & Fit).
assert(Base:w2n hp<=w2n heap_limit) by lia.
assert(R:w2n fr+48<=dimword 64) by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp) by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n heap_limit ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;change(w2n heap_limit) with scratchStart in Lo;lia. }
destruct(initialize_measured_node s t fr node hp (n2w 2) 0 ret M (proj1 P) Base Fr Node Tag (or_introl(conj eq_refl eq_refl)) (Apart (byte_align hp) ltac:(lia)) Run)
as (clen & cf & Buf & Cl & Pay & Clsize & CF & Keep);rewrite N.add_0_r in Pay.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a) by(intros a H;apply Keep;[left;exact H|apply Apart;lia]).
assert(Saved:forall a,extension_cells node child a ->memory t a=memory s a) by(intros a H;apply Old,Below;exact H).
assert(AT:guest_arenas t).
{ apply(arena_check_sound walk_helpers walk_helpers_sound (function_body guestFn__node_rlp_begin) ltac:(vm_compute;reflexivity) s t (Some(panSem.Return ret)) M);[exists hp,fp,sp;auto|exact Run|exact Logic.I]. }
destruct AT as (h2 & f2 & s2 & Pt & Ot);pose proof(proj1 Pt) as H;rewrite Next in H;injection H as <-.
pose proof(begin_workspace_cells s t ret (proj1 M) Run) as G;pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as D.
exists next,f2,s2,st,pad,hp,clen,cf,child,tag,len;split;[exact Pt|split;[exact Ot|split;[rewrite G by(cbn;auto);exact StG|split;[rewrite G by(cbn;auto);exact Pg|]]]].
split;[rewrite Old by lia;exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[lia|]]]]]].
split;[rewrite Saved by(unfold extension_cells;cbn;auto);exact Ptr|split;[rewrite D;exact Pd|split;[rewrite Saved by(unfold extension_cells;cbn;auto);exact ChildTag|split;[rewrite Saved by(unfold extension_cells;cbn;auto);exact Length|]]]].
split;[intros a [Meta|Hi];[left;specialize(Below a Meta);lia|right;exact Hi]|].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(ref_width_ceiling child tag len);pose proof(width_room clen cf);change heapEnd with 33806089704 in Clsize.
change(dimword 64) with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
Qed.
End Qawv.

Module Qa1l.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Definition finish_branch_data {F} (s:state 64 F) fr node:=
exists hp fp sp st pad child tag len value vlen vf,
let frame:=saved_branch_cells(memory s)node child tag value vlen in
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
memory s node=panSem.Word(n2w 3) /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0) /\
branch_offset(slot_width child tag len)0 16+string_width vlen vf+9<dimword 64 /\
memory s(node+n2w 160)%w=panSem.Word value /\memory s(node+n2w 168)%w=panSem.Word vlen /\
memaddrs s(node+n2w 160)%w /\memaddrs s(node+n2w 168)%w /\first_at s value vlen vf /\
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) /\
w2n vlen+9<dimword 64 /\~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(forall i,i<16 ->ordinaryDomain(slot_address node i)) /\
(forall i,i<16 ->memory s(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->memory s(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->memory s(child i+n2w 16)%w=panSem.Word(len i)))) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w).
Theorem branch_finish_links {F} (s t:state 64 F) sp fr rest node:mapped s ->
packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->finish_branch_data s fr node ->
evaluate(fill_finish_call,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map (_ & Low & Top & Links) Nd (hp & fp & scratch & st & pad & child & tag & len & value & vlen & vf &
P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 &
Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash) Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 Map) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ _ (proj2 Keys)).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _) as [Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
destruct(finish_branch_frame entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg (proj2 Keys)(proj1 Keys) Tag Initial Small (Field 160 value Ptr Pm)(Field 168 vlen Len Lm) First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(saved_branch_outside _ _ _ _ _ _ _ Below) ltac:(intros a _;reflexivity) Size C8 C16 Table
(saved_branch_reads _ _ _ _ _ _ _ Reads) As Ap Rs Rp St Pad Hash Run) as (_ & _ & _ & _ & Saved).
intros a InA;apply Saved;right;right;pose proof(member_above_scratch _ _ _ Links a InA);change(w2n heap_limit) with scratchStart;lia.
Qed.
End Qa1l.

Module QkY.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Import Qa1l Qawv QaVg Qb1W Qma.
Definition slot_at (m:word_heap) node i:=theWord(m(slot_address node i)).
Definition tag_at (m:word_heap) node i:=theWord(m(slot_at m node i)).
Definition length_at (m:word_heap) node i:=theWord(m(slot_at m node i+n2w 16)%w).
Lemma prefix_ref_ceiling child tag len k:slot_prefix(slot_width child tag len)0 k<=33*N.of_nat k.
Proof. induction k;[reflexivity|cbn [slot_prefix];rewrite Nat2N.inj_succ;assert(W:slot_width child tag len(N.of_nat k)<=33) by apply ref_width_ceiling;lia]. Qed.
Lemma first_at_from_domain {F} (s:state 64 F) value vlen:
((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) ->exists vf,first_at s value vlen vf.
Proof.
intros D;unfold first_at;destruct((n2w 0<+vlen)%w) eqn:Pos;[|exists(n2w 0);reflexivity].
cbn [eval ValWord];unfold mem_load_byte;destruct(memory s(byte_align value));destruct(classical_dec _) as [Yes|No];[eexists;reflexivity|exfalso;apply No,D;reflexivity].
Qed.
Definition branch_input {F} (s:state 64 F) (node hp st pad:word64):=
let m:=memory s in let child:=slot_at m node in let tag:=tag_at m node in let len:=length_at m node in
let value:=theWord(m(node+n2w 160)%w) in let vlen:=theWord(m(node+n2w 168)%w) in
let frame:=saved_branch_cells m node child tag value vlen in
m node=panSem.Word(n2w 3) /\memaddrs s(node+n2w 160)%w /\memaddrs s(node+n2w 168)%w /\
((n2w 0<+vlen)%w=true ->memaddrs s(byte_align value)) /\w2n vlen<=heapEnd /\
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(forall i,i<16 ->ordinaryDomain(slot_address node i)) /\aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) /\
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w).
Theorem branch_cells_give_finish {F} (s:state 64 F) fr node hp fp sp st pad:
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->branch_input s node hp st pad ->finish_branch_data s fr node.
Proof.
intros P O Sg Pg Pay;unfold branch_input.
set(m:=memory s);set(child:=slot_at m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros (Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash).
destruct(first_at_from_domain s value vlen D) as (vf & First).
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[exact Kind|split;[exact Pay|]]]]]].
pose proof(prefix_ref_ceiling child tag len 16) as Ref;change(branch_offset(slot_width child tag len)0 16<=528) in Ref.
pose proof(width_room vlen vf) as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64) with 18446744073709551616;lia|split;[apply identify_word|split;[apply identify_word|split;[exact DV|split;[exact DL|split;[exact First|split;[exact Below|]]]]]]].
split;[change(dimword 64) with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros;split;[apply identify_word|intros;split;[apply identify_word|intros;apply identify_word]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End QkY.

Module Qc9Q.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Import Qa1l Qawv QaVg Qb1W Qma.
Import QkY.
Theorem branch_finish_from_snapshot {F} (s t:state 64 F) fr node hp fp sp st pad:
arena_pointers t hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals t)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals t)(strlit "keccak_pad")=Some(ValWord pad) ->
memory t(fr+n2w 40)%w=panSem.Word(n2w 0) ->memory t node=memory s node ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
branch_input s node hp st pad ->finish_branch_data t fr node.
Proof.
intros P O Sg Pg Pay Node Dom BE Same;unfold branch_input.
set(m:=memory s);set(child:=slot_at m node);set(tag:=tag_at m node);set(len:=length_at m node).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros (Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash).
destruct(first_at_from_domain s value vlen D) as (vf & First).
assert(Keep:forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->memory t a=m a) by(intros a H;exact(Same a(Below a H))).
assert(V:memory t(node+n2w 160)%w=panSem.Word value).
{ rewrite Keep by(right;left;cbn;auto);apply identify_word. }
assert(L:memory t(node+n2w 168)%w=panSem.Word vlen).
{ rewrite Keep by(right;left;cbn;auto);apply identify_word. }
assert(Fir:first_at t value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ Dom BE);[apply Keep;right;right;auto|exact First]. }
exists hp,fp,sp,st,pad,child,tag,len,value,vlen,vf;split;[exact P|split;[exact O|split;[exact Sg|split;[exact Pg|split;[rewrite Node;exact Kind|split;[exact Pay|]]]]]].
pose proof(prefix_ref_ceiling child tag len 16) as Ref;change(branch_offset(slot_width child tag len)0 16<=528) in Ref.
pose proof(width_room vlen vf) as Vw;change heapEnd with 33806089704 in Bound.
split;[change(dimword 64) with 18446744073709551616;lia|split;[exact V|split;[exact L|split;[rewrite Dom;exact DV|split;[rewrite Dom;exact DL|split;[exact Fir|split;[exact Below|]]]]]]].
split;[change(dimword 64) with 18446744073709551616;lia|split;[exact C8|split;[exact C16|split;[exact Table|split]]]].
- intros i I;assert(K:forall a,a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w) ->memory t a=m a).
{ intros;apply Keep;left;exists i;auto. }
split;[rewrite K by auto;apply identify_word|intros N;split;[rewrite K by auto;apply identify_word|intros Tg;rewrite K by auto 6;apply identify_word]].
- exact(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad Hash)))))).
Qed.
End Qc9Q.

Module QbaP.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Import Qa1l Qawv QaVg Qma.
Import QkY.
Import Qc9Q Qb1W.
Theorem begin_installs_branch_data {F} (s t:state 64 F) fr node hp fp sp st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "fr")fr ->eval s begin_tag=Some(ValWord(n2w 3)) ->w2n node+8<=w2n hp ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->branch_input s node hp st pad ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_branch_data t fr node.
Proof.
intros M P Ord St Pad Fr Tag Head Low High Input Run;destruct(initialize_branch_frame s t fr ret Fr Tag Run) as (Pay & Away).
pose proof(branch_begin_globals s t ret (proj1 M) Tag Run) as G.
pose proof(evaluate_invariants _ _ _ _ Run) as (D & _ & BE & _).
assert(End:w2n fr+48<=dimword 64) by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below;apply Away;intro E;apply(f_equal w2n) in E;rewrite frame_slot_offset in E by lia;destruct Ord as (_ & Hi & _);lia. }
exact(branch_finish_from_snapshot s t fr node hp fp sp st pad ltac:(unfold arena_pointers;rewrite G;exact P) Ord ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) Pay (Old node Head) D BE Old Input).
Qed.
End QbaP.

Module QlL.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qk6 Qll Qai6.
Import Qml.
Import Qmu QaSo QaSp.
Import QaUr Qmm Qmp Qmr.
Import QaYF.
Import QaVf QaZ1 QaZ2.
Import QaZ3 Qazr.
Import Qe2 Qip QaAz QhD Qkx QaVg QatL QaAA Qakn Qavs Qj5 QgS Qek QlP.
Import Qawu Qma QlC QhM Qmt QaV6.
Import QmV Qawv QbaP QkY Qa1l QaNb.
Definition finish_data {F} (s:state 64 F) fr node:=finish_leaf_data s fr node \/finish_extension_data s fr node \/finish_branch_data s fr node.
Definition begin_input {F} (s:state 64 F) node hp:=
leaf_input s hp node \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
(extension_input s node hp st pad \/(w2n node+8<=w2n hp /\branch_input s node hp st pad)).
Theorem begin_establishes_finish_data {F} (s t:state 64 F) fr node hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->begin_input s node hp ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_data t fr node.
Proof.
intros M P O Fr Node Low Room Input Run.
assert(Tag:forall kind,memory s node=panSem.Word kind ->eval s begin_tag=Some(ValWord kind)).
{ intros kind H;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & Read & _).
assert(V:v=ValWord kind) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact H|exact Read]);exact(eq_trans Read(f_equal Some V)). }
destruct Input as [(value & vlen & vf & K & Before & Ptr & Len & Pd & Ld & First & Sep & Bound)|(st & pad & St & Pad & [Ext|[Below Branch]])].
- left;exact(begin_installs_leaf_data s t fr node hp fp sp value vlen vf ret M P O Fr Node (Tag _ K) K Before Low Room Ptr Len Pd Ld First Sep Bound Run).
- right;left;apply(begin_installs_extension_data s t fr node hp fp sp st pad ret M P O St Pad Fr Node);try assumption.
apply Tag;destruct Ext as (child & tag & len & K & _);exact K.
- right;right;exact(begin_installs_branch_data s t fr node hp fp sp st pad ret M P O St Pad Fr (Tag _ (proj1 Branch)) Below Low Room Branch Run).
Qed.
Theorem begin_call_installs {F} (s t:state 64 F) fr_expr node_expr fr node hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->eval s fr_expr=Some(ValWord fr) ->eval s node_expr=Some(ValWord node) ->
scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->begin_input s node hp ->
evaluate(panLang.Call(Some(None,None))(strlit "_node_rlp_begin")[fr_expr;node_expr],s)=(None,t) ->finish_data t fr node.
Proof.
intros M P O Fr Node Low Room Input E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & rt & ret & z & A & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in A;rewrite Fr,Node in A;injection A as <-.
rewrite(proj1 M) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ begin_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
exact(begin_establishes_finish_data entry z fr node hp fp sp ret M P O (proj1 Keys)(proj2 Keys) Low Room Input Run).
Qed.
End QlL.

Module Qc9R.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Import Qa1l Qawv QaVg Qb1W Qma.
Import QkY.
Record same_branch_slots (m m':word_heap) node:Prop:={
same_slot:forall i,i<16 ->slot_at m' node i=slot_at m node i;
same_tag:forall i,i<16 ->slot_at m node i<>n2w 0 ->tag_at m' node i=tag_at m node i;
same_length:forall i,i<16 ->slot_at m node i<>n2w 0 ->tag_at m node i<>n2w 0 ->length_at m' node i=length_at m node i
}.
Lemma preserved_branch_slots m m' node:
(forall a,branch_metadata node(slot_at m node)(tag_at m node)a ->m' a=m a) ->same_branch_slots m m' node.
Proof.
intros Keep;assert(Ptr:forall i,i<16 ->slot_at m' node i=slot_at m node i).
{ intros i I;unfold slot_at;rewrite Keep;[reflexivity|exists i;auto]. }
constructor;[exact Ptr| |].
- intros i I N;unfold tag_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 6].
- intros i I N T;unfold length_at;rewrite Ptr by exact I;rewrite Keep;[reflexivity|exists i;auto 7].
Qed.
Lemma same_metadata m m' node:same_branch_slots m m' node ->forall a,
branch_metadata node(slot_at m' node)(tag_at m' node)a <->branch_metadata node(slot_at m node)(tag_at m node)a.
Proof.
intros [P T L] a;split;intros (i & I & [Slot|(N & [Self|(Tag & Cell)])]);exists i;split;try exact I;try(left;exact Slot).
- rewrite P in N,Self by exact I;auto.
- rewrite P in N,Cell by exact I;rewrite T in Tag by assumption;auto 6.
- rewrite P by exact I;auto.
- rewrite P by exact I;rewrite T by assumption;auto 6.
Qed.
Lemma same_reference_needs_digest m m' node i:same_branch_slots m m' node ->i<16 ->
needs_digest(slot_at m' node i)(tag_at m' node i)(length_at m' node i) ->
needs_digest(slot_at m node i)(tag_at m node i)(length_at m node i) /\length_at m' node i=length_at m node i.
Proof.
intros [P T L] I (NZ & Tag & Long);rewrite P in NZ by exact I;rewrite T in Tag by assumption.
rewrite L in Long by assumption;split;[exact(conj NZ(conj Tag Long))|apply L;assumption].
Qed.
End Qc9R.

Module Qc9S.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.

Import Qas8 QasN QasM Qes.
Import QasO.
Import QdG Qa1.
Import QlM QeJ QaG.
Import QbP QaCU Qko Qlb.
Import QaSq QaRm.
Import QaTj QaTk QVh.
Import Qaqa Qawu Qk8 Qay.
Import QauL QaiD Qai7.
Import Qag6 QU.
Import QaXd QaZ Qi3 QaP.
Import QaYG.
Import SourceSemantics.
Import QpX.
Import Qax2 Qa47.
Import Qiw Qaa5.
Import QaRn.
Import QaNX Qa48 Qazr Qakn Qj5 QlP QgS Qek.
Import Qa1l Qawv QaVg Qb1W Qma.
Import QkY.
Import Qc9R.
Theorem branch_input_frame {F} (s t:state 64 F) node hp next st pad:
branch_input s node hp st pad ->memaddrs t=memaddrs s ->w2n hp<=w2n next ->memory t node=memory s node ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->branch_input t node next st pad.
Proof.
unfold branch_input;set(m:=memory s);set(other:=memory t).
set(value:=theWord(m(node+n2w 160)%w));set(vlen:=theWord(m(node+n2w 168)%w)).
intros (Kind & DV & DL & D & Bound & Below & C8 & C16 & Table & As & Ap & Rs & Rp & St & Pad & Hash) Dom Rise Tag Same.
assert(Keep:forall a,branch_metadata node(slot_at m node)(tag_at m node)a \/branch_value_sources node value vlen a ->other a=m a) by(intros a Src;apply Same,Below;exact Src).
assert(E160:other(node+n2w 160)%w=m(node+n2w 160)%w) by(apply Keep;right;left;cbn;auto).
assert(E168:other(node+n2w 168)%w=m(node+n2w 168)%w) by(apply Keep;right;left;cbn;auto).
rewrite E160,E168;fold value vlen;rewrite Dom;change(memory t node=memory s node) in Tag;change(other node=m node) in Tag;rewrite Tag.
assert(Slots:same_branch_slots m other node) by(apply preserved_branch_slots;intros a H;apply Keep;auto).
assert(H:forall a,cells(saved_branch_cells other node(slot_at other node)(tag_at other node)value vlen)a ->
cells(saved_branch_cells m node(slot_at m node)(tag_at m node)value vlen)a).
{ intros a [Meta|[V|High]];[left;exact(proj1(same_metadata m other node Slots a)Meta)|right;auto|right;auto]. }
split;[exact Kind|split;[exact DV|split;[exact DL|split;[exact D|split;[exact Bound|split]]]]].
- intros a [Meta|V];[pose proof(Below a(or_introl(proj1(same_metadata m other node Slots a)Meta)))|pose proof(Below a(or_intror V))];lia.
- split;[intros Live;apply C8,H,Live|split;[intros Live;apply C16,H,Live|split;[exact Table|]]].
split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[intros a A;apply St,H,A|split;[intros a A;apply Pad,H,A|]]]]]].
intros i I Need;destruct(same_reference_needs_digest m other node i Slots I Need) as (Old & L).
rewrite(same_slot _ _ _ Slots i I),L;destruct(Hash i I Old) as (Ptr & Safe & Sep);split;[exact Ptr|split;[exact Safe|intros A;apply Sep,H,A]].
Qed.
End Qc9S.

Module Qnu.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qk6 Qll Qai6.
Import Qml.
Import Qmu QaSo QaSp.
Import QaUr Qmm Qmp Qmr.
Import QaYF.
Import QaVf QaZ1 QaZ2.
Import QaZ3 Qazr.
Import Qe2 Qip QaAz QhD Qkx QaVg QatL QaAA Qakn Qavs Qj5 QgS Qek QlP.
Import Qawu Qma QlC QhM Qmt QaV6.
Import QmV Qawv QbaP QkY Qa1l QaNb.
Import QlL Qc9S.
Lemma extension_input_frame {F} (s t:state 64 F) node hp st pad:extension_input s node hp st pad ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->extension_input t node hp st pad.
Proof.
intros(child & tag & len & K & Bounds & Ptr & Dom & Tag & Len & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16) D Same.
assert(Keep:forall a,extension_cells node child a ->memory t a=memory s a) by(intros a H;apply Same,Below;exact H).
exists child,tag,len;rewrite Same by lia;split;[exact K|split;[exact Bounds|]].
split;[rewrite Keep by(unfold extension_cells;cbn;auto);exact Ptr|split;[rewrite D;exact Dom|split;[rewrite Keep by(unfold extension_cells;cbn;auto);exact Tag|split;[rewrite Keep by(unfold extension_cells;cbn;auto);exact Len|]]]].
exact(conj Below(conj As(conj Ap(conj Rs(conj Rp(conj St(conj Pad(conj Digest(conj C8 C16))))))))).
Qed.
Theorem begin_input_frame {F} (s t:state 64 F) node hp:begin_input s node hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->begin_input t node hp.
Proof.
intros [Leaf|(st & pad & S & P & [Ext|[Lo Br]])] D BE G Same.
- left;exact(leaf_input_frame s t hp node D BE Same Leaf).
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|left;exact(extension_input_frame s t node hp st pad Ext D Same)]].
- right;exists st,pad;rewrite !G by(cbn;auto);split;[exact S|split;[exact P|right;split;[exact Lo|exact(branch_input_frame s t node hp hp st pad Br D (N.le_refl _) (Same node Lo) Same)]]].
Qed.
End Qnu.

Module QnK.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh QdV Qae Qat Qcp QgK QaW ProtectedGlobal QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58 Q73.
Import QZo Qadj.
Import QXa Q2a Qv5 Qbu Qbi.
Import QkJ Qb3.
Import Qja.
Import QwX Qadk Qa9 Qdb.
Import QjI Qes Qkc.
Import Qanw Q7C.
Import QlJ QcS.
Import QGx Qam7.
Import QaM Qai6 Qap9 Q6J Qap8 Q9f.
Local Opaque header_width.
Import QUv.
Import Qaq7 QaqM Qag6.
Import QaoF.
Import QaiD QabV.
Import alignment.
Import Qai7.
Import Qas8 QasN QasM Qes.
Import QasO.
Import Qk6 Qll Qai6.
Import Qml.
Import Qmu QaSo QaSp.
Import QaUr Qmm Qmp Qmr.
Import QaYF.
Import QaVf QaZ1 QaZ2.
Import QaZ3 Qazr.
Import Qe2 Qip QaAz QhD Qkx QaVg QatL QaAA Qakn Qavs Qj5 QgS Qek QlP.
Import Qawu Qma QhM Qmt QaV6.
Import QmV QlC.
Import QlL Qnu.
Import QbP QgW QaU QqQ.
Theorem scratch_frame_call {F} (s t:state 64 F) hp fp sp pc ls rt value:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
lookup_code guest_table(strlit "scratch_alloc")[ValWord(n2w 48)]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),t) ->
let q:=scratch_base(n2w 48)sp in value=ValWord q /\arena_pointers t hp fp q /\ordered_arenas hp fp q /\
w2n q+48<=w2n sp /\memory t=memory s /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros M P O L Run q;destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as (n & [= <-] & Arg & ->).
assert(A:guest_arenas(set_locals ls(dec_clock s))) by(exists hp,fp,sp;exact(conj P O)).
destruct(scratch_preserves_arenas (set_locals ls(dec_clock s)) t (n2w 48) value A (proj1 M) Arg Run) as (hh & ff & ss & P2 & O2).
destruct(scratch_sized_return (n2w 48) (set_locals ls(dec_clock s)) t value (proj1 M) Arg Run) as (p & f & Sp & Fp & Above & Room & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in Sp;rewrite(proj2(proj2 P)) in Sp;injection Sp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord f)) in Fp;rewrite(proj1(proj2 P)) in Fp;injection Fp as <-.
change(globals t=globals s |+ (strlit "scratch_ptr",ValWord q)) in G.
assert(Pt:arena_pointers t hp fp q).
{ unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;destruct P as (H & Fp & Sp);auto. }
destruct P2 as (H & Fp & Sp);rewrite(proj1 Pt) in H;injection H as <-;rewrite(proj1(proj2 Pt)) in Fp;injection Fp as <-;rewrite(proj2(proj2 Pt)) in Sp;injection Sp as <-.
destruct O as (_ & _ & _ & Order & _);exact(conj eq_refl(conj Pt(conj O2(conj(Room Order)(conj Mem G))))).
Qed.
End QnK.

Module QnL.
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
Import combin.
Definition field_address key off:exp 64:=Op Add [Var Local key;panLang.Const off].
Inductive field_source:=field_literal (w:word64)|field_local (key:decname).
Definition field_expr f:exp 64:=match f with field_literal w=>panLang.Const w|field_local k=>Var Local k end.
Definition field_value {F} (s:state 64 F) f:=match f with field_literal w=>Some(ValWord w)|field_local k=>FLOOKUP(locals s)k end.
Fixpoint constructor_tail key (fs:list(word64*field_source)):prog 64:=
match fs with []=>panLang.Return(Var Local key)|(off,f)::rest=>Seq(panLang.Store(field_address key off)(field_expr f))(constructor_tail key rest) end.
Fixpoint constructor_word {F} (s:state 64 F) base (fs:list(word64*field_source)) (addr:word64) (old:word_lab 64):option(word_lab 64):=
match fs with []=>Some old|(off,f)::rest=>match field_value s f with
|Some(Val v)=>constructor_word s base rest addr (if decide(addr=(base+off)%w) then v else old)
|_=>None end end.
Lemma constructor_word_locals {F} (s t:state 64 F) base fs addr old:locals s=locals t ->
constructor_word s base fs addr old=constructor_word t base fs addr old.
Proof. intros L;induction fs as [|[off f] rest IH] in old|-*;[reflexivity|].
cbn [constructor_word];assert(E:field_value s f=field_value t f) by(destruct f;cbn [field_value];congruence).
rewrite E;destruct(field_value t f) as [[]|];auto. Qed.
Lemma constructor_word_sound {F} key fs (s t:state 64 F) base ret:
has_word s key base -> (forall off f,In (off,f) fs ->exists v,field_value s f=Some(Val v)) ->
evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->
forall a,constructor_word s base fs a(memory s a)=Some(memory t a).
Proof.
induction fs as [|[off f] rest IH] in s|-*;intros W Values Run a.
- cbn [constructor_tail] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite W in Run;destruct (_<=?_);[now injection Run as _ <-|discriminate].
- destruct(Values off f (or_introl eq_refl)) as (v & V).
change(evaluate(Seq(panLang.Store(field_address key off)(field_expr f))(constructor_tail key rest),s)=(Some(panSem.Return ret),t)) in Run.
assert(A:eval s(field_address key off)=Some(ValWord(base+off)%w)) by(exact(increment_eval s key base off W)).
assert(B:eval s(field_expr f)=Some(Val v)) by(destruct f;exact V).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _)) in Run;cbn [evaluate_body] in Run;rewrite A,B in Run;cbn [ValWord flatten mem_stores] in Run.
unfold mem_store in Run;destruct(classical_dec _) as [Valid|];[|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(u:=st) in Run end.
cbn [constructor_word];rewrite V;rewrite(constructor_word_locals s u base rest a _ eq_refl).
assert(Update:memory u a=(if decide(a=(base+off)%w) then v else memory s a)) by(unfold u;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;repeat destruct(decide _);congruence).
rewrite <-Update;eapply IH;[exact W|intros i g Member;apply(Values i g);right;exact Member|exact Run].
Qed.
End QnL.

Module QnQ.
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
Import combin.
Import QnL.
Theorem stored_fields_in_domain {F} key fs (s t:state 64 F) base ret:
has_word s key base ->(forall off f,In(off,f) fs ->exists v,field_value s f=Some(Val v)) ->
evaluate(constructor_tail key fs,s)=(Some(panSem.Return ret),t) ->
forall off f,In(off,f) fs ->memaddrs s(base+off)%w.
Proof.
induction fs as [|[i g] rest IH] in s|-*;intros W Values Run off f Member;[contradiction|].
destruct(Values i g(or_introl eq_refl)) as (v & V).
assert(A:eval s(field_address key i)=Some(ValWord(base+i)%w)) by(exact(increment_eval s key base i W)).
assert(B:eval s(field_expr g)=Some(Val v)) by(destruct g;exact V).
change(evaluate(Seq(panLang.Store(field_address key i)(field_expr g))(constructor_tail key rest),s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Store _ _)) in Run;cbn [evaluate_body] in Run;rewrite A,B in Run;cbn [ValWord flatten mem_stores] in Run.
unfold mem_store in Run;destruct(classical_dec _) as [Valid|];[|discriminate].
destruct Member as [Pair|Member];[injection Pair as <- <-;exact Valid|].
lazymatch type of Run with evaluate(_,?st)=_=>exact(IH st W (fun j h Inside=>Values j h(or_intror Inside)) Run off f Member) end.
Qed.
End QnQ.

Module Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qay QbW Qaf.
Lemma reach_first {F} p (s:state 64 F) q u:reached p s q u ->
(p=q /\ s=u) \/ exists a t,child_run p s a t /\ reached a t q u.
Proof.
induction 1;[left;auto|right;destruct IHreached as [(-> & ->)|(a & t & A & Tail)]].
- exists q,u;split;[assumption|constructor].
- exists a,t;split;[exact A|eapply reached_child;eassumption].
Qed.

Definition initializer_safe {F} (p:prog 64) (s:state 64 F):=
forall u,reached p s (function_body guestFn_state_init) u ->guest_arenas u.
Definition arena_path {F} p:=forall s:state 64 F,mapped s ->guest_arenas s ->initializer_safe p s.
Definition excluded:=excludes_site state_init_mark outside_state_init.
Lemma excluded_safe {F} p (s:state 64 F):code s=guest_table ->excluded p=true ->initializer_safe p s.
Proof.
intros C E u R;pose proof(excluded_reach _ _ state_init_exclusions _ _ _ _ C E R) as Off;discriminate Off.
Qed.
Lemma safe_children {F} p (s:state 64 F):state_init_mark p=false ->
(forall q u,child_run p s q u ->initializer_safe q u) ->initializer_safe p s.
Proof.
intros Off Step u R;destruct(reach_first _ _ _ _ R) as [(-> & ->)|(a & b & A & B)].
- discriminate Off.
- exact(Step _ _ A _ B).
Qed.
Lemma arena_path_skip {F} p:excluded p=true ->@arena_path F p.
Proof. intros Q s M _;apply excluded_safe;[exact(proj1 M)|exact Q]. Qed.
Lemma arena_path_decl {F} k sh e p:@arena_path F p ->@arena_path F (Dec k sh e p).
Proof.
intros Path s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst;apply Path;assumption.
Qed.
Lemma arena_path_seq {F} a b:state_init_mark(Seq a b)=false ->
@arena_path F a -> @arena_path F b ->
(forall s t:state 64 F,mapped s ->guest_arenas s ->evaluate(a,s)=(None,t) ->guest_arenas t) ->
@arena_path F (Seq a b).
Proof.
intros Off L R Keep s M A;apply safe_children;[exact Off|].
intros q u Step;inversion Step;subst;[apply L;assumption|].
apply R;[eapply mapped_preserved;eassumption|eapply Keep;eassumption].
Qed.
Lemma excluded_call {F} (s:state 64 F) f args pc ls rt:code s=guest_table ->
outside_state_init f=true ->entry_call s f args pc ls rt ->initializer_safe pc (set_locals ls(dec_clock s)).
Proof.
intros C Filt E;apply excluded_safe;[exact C|exact(excluded_body _ _ state_init_exclusions _ _ _ _ _ _ C E Filt)].
Qed.
Lemma arena_path_bind {F} k sh f args p:outside_state_init f=true ->
@arena_call_effect F f -> @arena_path F p ->@arena_path F (DecCall k sh f args p).
Proof.
intros Off Keep Path s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- eapply excluded_call;[exact(proj1 M)|exact Off|eassumption].
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & Cl);rewrite(proj1 M) in L end.
apply Path.
+ match goal with E:evaluate(_,?entry)=_ |- _=>exact(mapped_preserved _ entry _ _ E M) end.
+
match goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?z) |- _=>exact(Keep _ _ _ _ L (dec_clock s) z v M A E) end.
Qed.
End Qbc.

Module Qkt.
Import Base Classical.
Import string.
Import mlstring.
Import QbW Q2a.

Definition entry_routines := map strlit [
"sha256_init";"keccak_init";"ssz_init";"keccak_f1600";
"keccak_absorb_block";"memcpy";"memzero";"keccak256";
"mpt_init";"u256_ws_init";"secp256k1_init";"bn254_init";
"bls_consts_init";"bls_lib_init";"bls_precompiles_init";"ripemd160_init";
"blake2_init";"header_init";"heap_mark";"st_be32";
"bswap64";"st_be64";"addr_from_words";"fork_init";
"ssz_fail";"ssz_split_var_list";"decode_bytes_list";"ssz_check_offsets";
"udivmod";"ssz_fixed_list_count";"decode_payload";"decode_requests";
"decode_stateless_input";"input_blob";"host_input_byte";"host_input_le32";
"precheck_host_ssz_header";"decode_host_input";"ceil_log2";"max";
"sha256_pair";"st_le32";"st_le64";"mix_in_length";
"pack_bytes";"htr_u64_at"].
Definition entry_arenas := fold_left add_arena_routine entry_routines arena_primitives.
Lemma entry_arena_checked {F} : @arena_env F entry_arenas.
Proof. exact (@fold_arena_env F _ _ (@primitive_arena_env F)). Qed.
End Qkt.

Module QpY.
Import Base Classical.
Import string.
Import mlstring.
Import QbW Qkt QGj.
Definition checkpoint_routines := map strlit ["evm_init";"merkleize";"htr_bytes_list";"htr_bytes_vector";"merkleize_progressive";"htr_plist_chunks";"htr_pbytes";"htr_pcontainer";"htr_withdrawal";"htr_payload";"htr_bdep";"htr_bexit";"htr_cons";"htr_deposit";"htr_wdreq";"htr_request_list";"htr_requests";"htr_new_payload_request"].
Definition checkpoint_env := fold_left add_marked_routine checkpoint_routines entry_arenas.
Lemma checkpoint_env_sound {F} : @arena_env F checkpoint_env.
Proof. exact (@fold_marked_env F _ _ (@entry_arena_checked F)). Qed.

Lemma checkpoint_members : forallb checkpoint_env checkpoint_routines=true.
Proof. vm_compute;reflexivity. Qed.
End QpY.

Module Qis.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QpY QbW Qay QN QT QQ QiV Qsx Qmo Qk2.

Definition first_initializer := panLang.Call (Some(None,None)) (strlit "mem_init") [] : prog 64.
Definition following_initializers := match startup_prefix with Seq _ tail=>tail | other=>other end.

Lemma init_lookup : FLOOKUP guest_table (strlit "mem_init")=Some([],(function_body guestFn_mem_init,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma first_initializer_arenas {F} (s t:state 64 F) : mapped s -> base_addr s=n2w sourceBase ->
evaluate(first_initializer,s)=(None,t) -> guest_arenas t.
Proof.
intros M Base E;unfold first_initializer in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;unfold lookup_code in E;rewrite init_lookup in E;destruct (_ && _)%bool;[|discriminate E].
destruct (N.eqb (clock s) 0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(function_body guestFn_mem_init,_)) as [[exit|] u] eqn:B;[destruct exit|];try discriminate.
destruct (negb _);[discriminate|injection E as <-].
match type of B with evaluate(_,?start)=_=>exact (init_arenas start _ _ Base B) end.
Qed.
End Qis.

Module Qij.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbT Qis Qkt QbW Qay Qae QQ QT QaL QaA Qao Qa1 Qau.
Definition after_keccak_init (f:funname):bool:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Definition scratch_key_table key:=List.forallb(entry_ok key after_keccak_init)(functions guestAst).
Example checked_scratch_keys:scratch_key_table(strlit "keccak_st") && scratch_key_table(strlit "keccak_pad")=true.
Proof. vm_compute;reflexivity. Qed.

Definition after_sponge_startup:=match function_body guestFn_main with Seq _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Example checked_main_suffix:keeps_key(strlit "keccak_st") after_keccak_init after_sponge_startup &&
keeps_key(strlit "keccak_pad") after_keccak_init after_sponge_startup=true.
Proof. vm_compute;reflexivity. Qed.
Lemma runtime_layout {F} (s u:state 64 F) st pad frontier p:
code s=guest_table ->keccak_scratch_layout s st pad frontier ->reached after_sponge_startup s p u ->
keccak_scratch_layout u st pad frontier.
Proof.
intros C (S & P & Bounds) R.
destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys) as (Cs & Cp).
destruct(proj1(Bool.andb_true_iff _ _) checked_main_suffix) as (Qs & Qp).
pose proof(proj2(reached_keeps_key _ _ Cs after_sponge_startup s p u C Qs R)) as L.
pose proof(proj2(reached_keeps_key _ _ Cp after_sponge_startup s p u C Qp R)) as M.
unfold keccak_scratch_layout;rewrite L,M;auto.
Qed.
Definition sha_start:=discard "sha256_init"[].
Definition sponge_start:=discard "keccak_init"[].
Example main_scratch_prefix:function_body guestFn_main=Seq first_initializer(Seq sha_start(Seq sponge_start after_sponge_startup)).
Proof. reflexivity. Qed.
End Qij.

Module Qap.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbT Qis Qkt QbW Qay Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qij Qat QuK Qes QlM QaG Qa9 QdG.
Local Opaque evaluate guest_table.
Lemma mem_start_pointer {F} (s a:state 64 F):
code s=guest_table ->evaluate(first_initializer,s)=(None,a) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord(base_addr s)).
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C init_lookup L) as ->.
unfold function_body in B;cbn [guestFn_mem_init body] in B.
do 3 (rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B;
rewrite(evaluate_eqn(Assign _ _ _)) in B;cbn [evaluate_body eval] in B;
match type of B with context[if ?c then _ else _]=>destruct c end;[|discriminate B]).
rewrite evaluate_eqn in B;cbn [evaluate_body eval] in B;destruct(_<=?_) in B;[injection B as _ <-|discriminate B].
cbn [empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma sha_start_pointer {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(sha_start,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next (heap_next hp(n2w 64))(n2w 128))).
Proof.
intros C Hp Hi E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "sha256_init")=Some([],(function_body guestFn_sha256_init,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e) in * end.
destruct(returning_sequence(allocate_global_bytes(strlit "sha_st")64) _ entry z rv eq_refl B) as (a & A & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "sha_pad")128) _ a z rv eq_refl E1) as (b & P & End).
destruct(allocate_global_layout entry a _ 64 hp C Hp Hi eq_refl A) as (_ & Hi1 & _ & G).
set(next:=heap_next hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 128 next (eq_trans(evaluate_code_invariant _ _ _ _ A) C) Ha Hi1 eq_refl P) as (_ & _ & _ & G2).
destruct(encoding_return b z (panLang.Const(n2w 0))(n2w 0) rv eq_refl End) as (-> & ->).
cbn [set_locals empty_locals globals];rewrite G2,!FLOOKUP_UPDATE;reflexivity.
Qed.
Definition sponge_state_address:word 64:=n2w 2701132160.
Definition sponge_pad_address:word 64:=n2w 2701132360.
Definition sponge_frontier:word 64:=n2w 2701132496.
Theorem fixed_runtime_scratch_layout {F} (s a b c:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(first_initializer,s)=(None,a) ->
evaluate(sha_start,a)=(None,b) ->evaluate(sponge_start,b)=(None,c) ->
forall p u,reached after_sponge_startup c p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mem Sha Sponge p u Path.
pose proof(mapped_preserved _ _ _ _ Mem M) as Ma.
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
pose proof(mem_start_pointer s a (proj1 M) Mem) as Hp;rewrite Base in Hp.
pose proof(sha_start_pointer a b _ (proj1 Ma) Hp ltac:(vm_compute;discriminate) Sha) as Hb.
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Sponge Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "keccak_init")=Some([],(function_body guestFn_keccak_init,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn L) as ->.
destruct(keccak_init_layout (set_locals ls(dec_clock b)) z _ rv (proj1 Mb) Hb ltac:(vm_compute;discriminate) B) as (Layout & Rest).
refine(runtime_layout _ _ _ _ _ _ (proj1 Mc) _ Path).
exact Layout.
Qed.
End Qap.

Module Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbW Qay QN QT QQ QiV Qsx Qmo.

Import Qk2 QpY QmS Qnk Q2a.
Local Opaque guest_table evaluate.

Lemma decoded_arenas {F} (s t:state 64 F) : mapped s -> guest_arenas s ->
evaluate(input_call,s)=(None,t) -> guest_arenas t.
Proof.
intros M A E;unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- destruct (negb _);[discriminate|];destruct (is_valid_value _ _ _ _);[injection E as <-|discriminate].
exact (checkpoint_env_sound (strlit "decode_host_input") ltac:(vm_compute;reflexivity) _ _ _ _ L (dec_clock s) _ _ M A B).
- destruct (bool_decide _);[|discriminate];destruct (FLOOKUP _ _);[|discriminate];destruct (_ && _)%bool;[|discriminate].
exfalso;eapply (ends_path_sound decode_handler);[reflexivity|exact E].
Qed.


Lemma declaration_base {F} ds (s t:state 64 F) : evaluate_decls s ds=Some t -> base_addr t=base_addr s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context [match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
End Qav.

Module QcuE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qay QbW Qaf.
Import Qbc Q2a Qa5 QH7.
Lemma path_last {F} a b:state_init_mark(Seq a b)=false ->@arena_path F a ->excluded b=true ->@arena_path F (Seq a b).
Proof.
intros Off Left Right s M A;apply safe_children;[exact Off|].
intros q u Step;inversion Step;subst;[exact(Left _ M A)|].
eapply excluded_safe;[exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step))|exact Right].
Qed.
Lemma initializer_itself {F}:@arena_path F (function_body guestFn_state_init).
Proof.
intros s M A u R;destruct(reach_first _ _ _ _ R) as [(_ & ->)|(p & t & Step & Tail)];[exact A|].
assert(C:code t=guest_table) by (rewrite(reached_code _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step));exact(proj1 M)).
refine (excluded_safe p t C _ u Tail).
inversion Step;subst;vm_compute;reflexivity.
Qed.
Local Opaque guest_table evaluate function_body.
Lemma route_call {F} kind f args ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->@arena_path F body ->
(match kind with Some(_,Some(_,(_,h)))=>excluded h|_=>true end)=true ->
@arena_path F (panLang.Call kind f args).
Proof.
intros Decl Body Handler s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
- eapply excluded_safe;[rewrite(reached_code _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step));exact(proj1 M)|exact Handler].
Qed.
Local Transparent function_body.
Theorem attempt_initializer_path {F}:@arena_path F (function_body guestFn_run_attempt).
Proof.
unfold function_body;cbn [guestFn_run_attempt body].
repeat first [apply arena_path_decl
|eapply arena_path_bind;[reflexivity|first [apply headers_preserve_arenas|apply gas_limit_preserves_arenas|apply database_preserves_arenas]|]
|eapply path_last;[reflexivity| |vm_compute;reflexivity]
|eapply arena_path_seq;[reflexivity|apply arena_path_skip;vm_compute;reflexivity| |intros st fin M A E;eapply (arena_check_sound arena_primitives primitive_arena_env _ _ st fin None M A E Logic.I);reflexivity]
|eapply route_call;[exact(proj1 attempt_decls)|exact(@initializer_itself F)|reflexivity]].
Unshelve. all:reflexivity.
Qed.
End QcuE.

Module QcLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qay QbW Qaf.
Import QcuE Qbc QaUo.
Example attempt_unary:unary_decl "run_attempt" guestFn_run_attempt.
Proof. vm_compute;reflexivity. Qed.
Ltac wrapper_path fn decl path:=
unfold function_body;cbn [fn body];repeat apply arena_path_decl;
eapply path_last;[reflexivity| |reflexivity];
eapply route_call;[exact decl|exact path|reflexivity].
Theorem validation_initializer_path {F}:@arena_path F (function_body guestFn_verify_stateless_new_payload).
Proof.
destruct wrapper_declarations as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
assert(P1:@arena_path F (function_body guestFn_attempt_l1)) by (wrapper_path guestFn_attempt_l1 attempt_unary (@attempt_initializer_path F)).
assert(P2:@arena_path F (function_body guestFn_attempt_l2)) by (wrapper_path guestFn_attempt_l2 D1 P1).
assert(P3:@arena_path F (function_body guestFn_attempt_l3)) by (wrapper_path guestFn_attempt_l3 D2 P2).
assert(P4:@arena_path F (function_body guestFn_attempt_l4)) by (wrapper_path guestFn_attempt_l4 D3 P3).
assert(P5:@arena_path F (function_body guestFn_attempt_l5)) by (wrapper_path guestFn_attempt_l5 D4 P4).
assert(P6:@arena_path F (function_body guestFn_attempt_l6)) by (wrapper_path guestFn_attempt_l6 D5 P5).
assert(P7:@arena_path F (function_body guestFn_attempt_l7)) by (wrapper_path guestFn_attempt_l7 D6 P6).
wrapper_path guestFn_verify_stateless_new_payload D7 P7.
Qed.
End QcLS.

Module QcG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qay QbW Qaf.
Import Qbc Q2a Qa5 QH7.
Import Parameters SourceSemantics.
Import Qav QcuE QcLS QaUo Qmo Qk2 Qis QpY QG.
Local Opaque guest_table evaluate function_body.
Lemma route_bind_last {F} k sh f args p ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->@arena_path F body ->excluded p=true ->
@arena_path F (DecCall k sh f args p).
Proof.
intros Decl Body Tail s M A;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
apply Body;assumption.
- exact(excluded_safe _ _ (path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Step)) Tail).
Qed.
Definition after_mem_init:=match main_body with Seq _ b=>b|_=>Skip end.
Lemma main_after_memory_path {F}:@arena_path F after_mem_init.
Proof.
destruct wrapper_declarations as (_ & _ & _ & _ & _ & _ & _ & D).
unfold after_mem_init,main_body;cbn [guestFn_main body].
repeat first [apply arena_path_decl
|eapply route_bind_last;[exact D|exact(@validation_initializer_path F)|reflexivity]
|eapply arena_path_bind;[reflexivity|apply alloc_arena_call|]
|eapply arena_path_seq;[reflexivity|apply arena_path_skip;vm_compute;reflexivity| |first [apply decoded_arenas|intros st fin M A E;refine(arena_check_sound checkpoint_env checkpoint_env_sound _ _ st fin None M A E Logic.I);vm_compute;reflexivity]]].
Qed.
Lemma main_initialized_path {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->initializer_safe main_body s.
Proof.
intros M Base;change main_body with (Seq first_initializer after_mem_init);apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
- apply excluded_safe;[exact(proj1 M)|reflexivity].
- apply main_after_memory_path;[eapply mapped_preserved;eassumption|eapply first_initializer_arenas;eassumption].
Qed.
Theorem source_initializer_path {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
initializer_safe QG.entry_call s.
Proof.
intros M Base;apply safe_children;[reflexivity|].
intros q u Step;inversion Step;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
exact(main_initialized_path (set_locals ls(dec_clock s)) M Base).
Qed.

Import panProps.
Import Qak.
Local Transparent guest_table.
Local Opaque guestAst.
Lemma installed_initializer_arenas input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
forall st,reached QG.entry_call (set_clock k s0)(function_body guestFn_state_init) st ->
guest_arenas st.
Proof.
intros D;apply(source_initializer_path (set_clock k s0)).
- split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)].
- exact(Qav.declaration_base _ _ _ D).
Qed.
End QcG.

Module QhN.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Definition heap_observer (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::heap_writers).
Example observer_table:forallb(excluded_entry heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f heap_writers ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Let Valid p (s:state 64 F):=writes_other_heap p=true /\(lower<=clock s ->heap_in_range s).
Let Closed p:=excludes_site heap_observer writer_family p=true.
Lemma earlier_post p s q u:reached root start p s ->writes_other_heap p=true ->child_run p s q u ->
heap_post lower q u.
Proof.
intros Site Pure Edge;destruct(heap_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(heap_run_post root start lower Code Base Releases (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(reached_writer_post root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma ordinary_child p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->heap_in_range u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(earlier_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(earlier_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(earlier_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(earlier_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem reached_heap_observer:heap_in_range start ->writes_other_heap root=true ->
forall p s,reached root start p s ->heap_observer p=true ->lower<=clock s ->heap_in_range s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(ordinary_child _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body heap_observer writer_family observer_table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step heap_observer writer_family observer_table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach heap_observer writer_family observer_table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Reach.
End QhN.

Module QgY.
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


Definition init_only f:=bool_decide(f=strlit "mem_init").


Example post_init_marks:check_marks [] after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.
End QgY.

Module Qe6.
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
Import QhN Qan QaO QcC Qcv.
Theorem checked_heap_observer {F} root (start:state 64 F):code start=guest_table ->base_addr start=n2w sourceBase ->
heap_in_range start ->writes_other_heap root=true ->check_marks [] root=true ->
forall p s,reached root start p s ->heap_observer p=true ->heap_in_range s.
Proof.
intros C B Init Pure Checked;assert(Releases:releases_in_range_from root start 0).
{ apply(all_release_values_valid root start C Checked);intros lower Sites k sh tail s Visit Low.
exact(reached_heap_observer root start lower C B Sites Init Pure _ s Visit eq_refl Low). }
intros p s Path Mark;exact(reached_heap_observer root start 0 C B Releases Init Pure p s Path Mark (N.le_0_l _)).
Qed.
Import SourceSemantics.
Import QgY.
Example init_excludes_heap_observer:forallb(excluded_entry heap_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example post_init_heap_frame:writes_other_heap after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_observer_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
heap_observer p=true ->reached QG.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach heap_observer init_only init_excludes_heap_observer first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
apply(checked_heap_observer after_mem_init a (eq_trans (evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) (ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))) post_init_heap_frame post_init_marks p u More Mark) end.
Qed.
Local Transparent guest_table.
Local Opaque guestAst.


Theorem source_release_marks {F} (s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
releases_in_range_from QG.entry_call s 0.
Proof.
intros M Base;apply(release_follows_capture QG.entry_call s 0 (proj1 M) eq_refl).
intros k sh tail st Visit Earlier;exact(source_observer_heap s st (DecCall k sh(strlit "heap_mark")[] tail) M Base eq_refl Visit).
Qed.
End Qe6.

Module QnY.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Qcv Qm8.
Section GlobalTransfer.
Context {F:Type}.
Variable keys:list mlstring.
Variable valid:fmap mlstring(panSem.v 64)->Prop.
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Definition global_post lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->valid(globals s) ->valid(globals t).
Definition global_child_posts lower p (s:state 64 F):=forall q u,child_run p s q u ->global_post lower q u.
Definition local_global_check p:=forall k,List.In k keys ->keeps_key k(fun _=>true)p=true.
Lemma valid_destination kind key v (s:state 64 F):(forall k,List.In k keys ->destination_ok k(Some(kind,key))=true) ->
valid(globals s) ->valid(globals(set_kvar kind key v s)).
Proof.
intros Safe;apply(agrees (globals s));intros k In;destruct kind;[reflexivity|].
specialize(Safe _ In);apply bool_decide_spec in Safe;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate.
Theorem global_call_post lower kind f args (s:state 64 F):
local_global_check(Call kind f args) ->global_child_posts lower (Call kind f args)s ->
global_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply valid_destination;[|exact(Child I ltac:(destruct k;exact Lower) Range)].
intros x In;specialize(Q x In);change((true && (destination_ok x(Some(k,key)) && match h with Some(_,(_,b0))=>keeps_key x(fun _=>true)b0|None=>true end))%bool=true) in Q.
apply andb_true_iff in Q as [_ Q];apply andb_true_iff in Q;tauto.
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem global_binding_post lower key shape f args q (s:state 64 F):
global_child_posts lower (DecCall key shape f args q)s ->global_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
Lemma elementary_global_post lower p (s:state 64 F):code s=guest_table ->
(forall k,List.In k keys ->keeps_key k(fun _=>false)p=true) ->global_post lower p s.
Proof.
intros C Safe r t E _ _;apply agrees;intros k In;exact(run_keeps_key _ _ (no_callees_checked k) (p,s) C (Safe k In) _ _ E).
Qed.
Theorem global_step_post lower p (s:state 64 F):
code s=guest_table ->local_global_check p ->global_child_posts lower p s ->global_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_global_post;[exact C|intros k H;exact(Q k H)]|apply global_call_post;assumption|apply global_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End GlobalTransfer.
End QnY.

Module QaTl.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import Parameters.
Import QnW QbP Qay QnN Qah QN.
Open Scope N_scope.
Local Opaque guest_table evaluate arena_functions guest_arenas release_mark_ok.
Definition resumes_caller {a} (r:option(panSem.result a)):=match r with
|Some(panSem.Return _)|Some(Exception _ _)=>True|_=>False end.
Theorem primitive_resume_arenas {F} f vs pc ls sh (s t:state 64 F) r:
List.In f arena_functions ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->code s=guest_table ->
base_addr s=n2w sourceBase ->guest_arenas s ->release_mark_ok f (set_locals ls s) ->
evaluate(pc,set_locals ls s)=(r,t) ->resumes_caller r ->guest_arenas t.
Proof.
intros In L C Base Arenas Marks Run Res;destruct r as [[| | | |val|tag x|ev]|];cbn [resumes_caller] in Res;try exact(False_rect _ Res).
- exact(@primitive_return_arenas F f vs pc ls sh s t val In L C Base Arenas Marks Run).
- unfold lookup_code in L;destruct(FLOOKUP guest_table f) as [[ps [b rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(writer_exception_arenas (set_locals ls s)t f ps b rt tag x In D C Arenas Run).
Qed.
Definition locally_preserves_arenas p:=forall k,List.In k arena_fields ->keeps_key k (fun _=>true) p=true.


Lemma every_writer_listed:forallb (fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g))arena_functions)(arena_writers k))arena_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reflected_membership (names keys:list mlstring) (writers:mlstring->list mlstring):
forallb (fun k=>forallb(fun f=>existsb(fun g=>bool_decide(f=g)) names)(writers k))keys=true ->
forall k f,List.In k keys ->List.In f(writers k) ->List.In f names.
Proof.
intros T k f K W;apply forallb_forall with(x:=k) in T;[|exact K].
apply forallb_forall with(x:=f) in T;[|exact W].
apply existsb_exists in T as (g & In & Eq);apply bool_decide_spec in Eq;subst g;exact In.
Qed.
Lemma listed_writer k f:List.In k arena_fields ->List.In f(arena_writers k) ->List.In f arena_functions.
Proof. exact(reflected_membership arena_functions arena_fields arena_writers every_writer_listed k f). Qed.
Local Opaque arena_writers arena_fields.
Theorem guest_callee_arena_cases f ps p rt:
FLOOKUP guest_table f=Some(ps,(p,rt)) -> List.In f arena_functions \/ locally_preserves_arenas p.
Proof.
intros L;destruct(classic(List.In f arena_functions)) as [In|Outside];[left;exact In|right].
intros k K;destruct(direct_writer_or_keeps k f ps p rt L) as [W|OK];[exfalso;exact(Outside(listed_writer k f K W))|exact OK].
Qed.
End QaTl.

Module Qiz.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO QnN.
Import QnY Qan Ql0 QaTl Qay Qc2 QbP QnW.
Definition arena_globals (g:fmap mlstring(panSem.v 64)):=exists hp fp sp,
(FLOOKUP g(strlit "heap_ptr")=Some(ValWord hp) /\ FLOOKUP g(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP g(strlit "scratch_ptr")=Some(ValWord sp)) /\ordered_arenas hp fp sp.
Lemma same_arena_globals g h:(forall k,List.In k arena_fields ->FLOOKUP h k=FLOOKUP g k) ->arena_globals g ->arena_globals h.
Proof.
intros Eq (hp & fp & sp & (H & F & S) & Order);exists hp,fp,sp;split;[|exact Order].
rewrite !Eq by (cbn [arena_fields List.map List.In];auto);auto.
Qed.
Definition directly_safe:=local_global_check arena_fields.
Definition enters_arena_writer {F} p (s:state 64 F) q u:=exists f args ls sh,
List.In f arena_functions /\calls_here p f args /\QJ.entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Definition all_writer_exits f:=match FLOOKUP guest_table f with Some(_, (p,_))=>writer_exit_check false p|None=>false end.
Example checked_writer_exits:forallb all_writer_exits arena_functions=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma arena_call_class {F} p (s:state 64 F) q f args ls sh:
calls_here p f args ->QJ.entry_call s f args q ls sh ->code s=guest_table ->
directly_safe q \/enters_arena_writer p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(QaTl.guest_callee_arena_cases _ _ _ _ D) as [W|Safe];[right;exists f,args,ls,sh;auto|left;exact Safe].
Qed.
Lemma arena_child_class {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->directly_safe p ->
directly_safe q \/enters_arena_writer p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q].
all:try solve[left;intros k In;specialize(Q k In);cbn [keeps_key] in Q;apply andb_true_iff in Q;tauto|
left;intros k In;specialize(Q k In);cbn [keeps_key] in Q;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply arena_call_class;[split;reflexivity|exact H|exact C].
- eapply arena_call_class;[split;reflexivity|exact H|exact C].
- left;intros k In;specialize(Q k In);cbn [keeps_key] in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Definition release_sites {F} root (start:state 64 F):=forall p s f args b ls sh,
reached root start p s ->calls_here p f args ->QJ.entry_call s f args b ls sh ->
guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:release_sites root start.




End Post.
End Qiz.

Module QiE.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO Ql0 QnN.
Import Qan QbR Qjh Qjs Qax.
Import QhN Qiz QnY QnW Qay.
Definition arena_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::arena_functions).


Lemma arena_writer_allowed f:List.In f arena_functions ->arena_family f=true.
Proof. intro In;unfold arena_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:release_sites root start.
Let Valid p (s:state 64 F):=directly_safe p /\guest_arenas s.
Let Closed p:=excludes_site heap_observer arena_family p=true.






End Reach.
End QiE.

Module Qoh.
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
Import QhN Qan QaO QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.






Import QgY.
Lemma post_init_arena_frame:directly_safe after_mem_init.
Proof.
intros key In;cbn [arena_fields List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End Qoh.

Module Qsu.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcC.
Import Parameters.
Import Qcv Qm8 QaO QnN.
Import QnY Qan Ql0 QaTl Qay Qc2 QbP QnW.
Import Qiz QhN QiE.
Import Qax.
Local Opaque guest_table guestAst evaluate.
Definition releases_from {F} root (start:state 64 F) lower:=forall p s f args b ls sh,
reached root start p s ->calls_here p f args ->QJ.entry_call s f args b ls sh ->
lower<=clock s ->guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:releases_from root start lower.




End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower<=clock s ->guest_arenas s).
Let Closed p:=excludes_site heap_observer arena_family p=true.






End Reach.
End Qsu.

Module QiP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Qah.
Import Qsp.
Definition mark_key:=strlit "mark".
Definition scratch_checkpoint f (args:list(exp 64)) k:=
bool_decide(f=strlit "scratch_mark") && bool_decide(k=mark_key) && match args with []=>true|_=>false end.
Definition passes_local f:=bool_decide(f=strlit "_decode_witness_node_mpt").
Definition reads_local_mark (args:list(exp 64)):=match args with [Var Local k]=>bool_decide(k=mark_key)|_=>false end.
Definition checks_live_mark live f args:=(negb(bool_decide(f=strlit "scratch_release") &&reads_local_mark args) ||live) &&
(negb(passes_local f) ||(live && match args with [_;_;_;Var Local k]=>bool_decide(k=mark_key)|_=>false end)).
Definition keeps_live p:=frame_slot mark_key p &&keeps_key frame_ptr_key leaves_frame_ptr p.
Definition distinct_mark k:=negb(bool_decide(k=mark_key)).
Definition after_live live k f args:=scratch_checkpoint f args k || (live && distinct_mark k &&leaves_frame_ptr f).
Fixpoint check_live live (p:prog 64):bool:=match p with
|Seq a b=>check_live live a && check_live(live &&keeps_live a)b
|If _ a b=>check_live live a &&check_live live b
|While _ b=>check_live(live &&keeps_live b)b
|Dec k _ _ b=>check_live(live &&distinct_mark k)b
|DecCall k _ f args b=>checks_live_mark live f args &&check_live(after_live live k f args)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>checks_live_mark live f args &&check_live(live &&distinct_mark k && leaves_frame_ptr f)b
|panLang.Call _ f args=>checks_live_mark live f args
|_=>true end.
Definition live_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=check_live(passes_local(fst d))(fst(snd(snd d))).
Example guest_live_mark_checked:forallb live_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QiP.
